//! DER-44, TFQ-0635 — `fm/lean/WitnessedDifference/OriginalGenesisObserver.lean`.
//! Mirrors `GenesisTerm`, `Observer`, `historyUpdate`, `reached`,
//! `historyProfile`, `TypedLayers`, `adaptOriginal`, `originalFields`,
//! `Reachable`, `reachPresentation`, `StateContextCompatible`, `O1Criterion`,
//! `O2Criterion`, `parityObserver`, `forgottenHistoryContext`, and
//! `history_update_empty`, `history_update_append`, `history_update_snoc`,
//! `history_extension_unique`, `original_adapter_recovers_exact_source_fields`,
//! `original_adapter_preserves_all_histories`,
//! `original_adapter_does_not_invent_missing_layers`, `reach_presentation_onto`,
//! `unique_reachable_context_adapter_iff`,
//! `grammar_terminal_replacement_preserves_O1_O2`,
//! `full_six_classification_independence_fails`, `parity_observer_satisfies_O1`,
//! `identity_context_parity_observer_not_O2`,
//! `total_context_need_not_descend_to_reachable_memory`,
//! `forgotten_history_context_satisfies_O2`, `constant_profile_refutes_O1`,
//! `identity_updates_refute_O1`, `input_independent_updates_can_satisfy_O1`.
//!
//! Provenance: new. TFQM@e45ed2e:code/rust/src/wdp/genesis_observer.rs
//! (`OriginalGenesisObserver::history_state`, `history_profile`,
//! `contextual_profile`) and `wdp/legacy_six_observer.rs` were consulted; the
//! layout "finite memory table, initial state, profile labels, word contexts"
//! follows the former, but no code is carried: the legacy types are
//! string-labelled and bound to its history-transducer and descent modules.
//!
//! What is exact and what is bounded. The memory is finite, so `O1Criterion`
//! is decided exactly from the reachable states. Contexts act on words, not
//! on states, so `StateContextCompatible` and `O2Criterion` are searched over
//! words of length at most a declared bound: a returned witness is a genuine
//! witness; `None` only says none exists up to that bound.

use super::finite::{all_maps, check_table, Res};
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenesisTerm {
    Proved,
    Refuted,
    Unresolved,
    Outside,
    Refused,
}

/// A total word context `List D -> List D` from a small declared family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WordContext {
    Identity,
    Append(Vec<usize>),
    Prepend(Vec<usize>),
    Constant(Vec<usize>),
    /// `on_empty` for the empty word, `otherwise` for every other word.
    /// Lean `forgottenHistoryContext` is `EmptySwitch { [d], [] }`.
    EmptySwitch { on_empty: Vec<usize>, otherwise: Vec<usize> },
}

impl WordContext {
    pub fn apply(&self, word: &[usize]) -> Vec<usize> {
        match self {
            WordContext::Identity => word.to_vec(),
            WordContext::Append(tail) => [word, tail.as_slice()].concat(),
            WordContext::Prepend(head) => [head.as_slice(), word].concat(),
            WordContext::Constant(value) => value.clone(),
            WordContext::EmptySwitch { on_empty, otherwise } => {
                if word.is_empty() { on_empty.clone() } else { otherwise.clone() }
            }
        }
    }
    fn letters(&self) -> Vec<usize> {
        match self {
            WordContext::Identity => Vec::new(),
            WordContext::Append(w) | WordContext::Prepend(w) | WordContext::Constant(w) => w.clone(),
            WordContext::EmptySwitch { on_empty, otherwise } => [on_empty.as_slice(), otherwise.as_slice()].concat(),
        }
    }
}

/// The six-field observer `(initial, update, profile, context, Grammar,
/// terminal)`: `update[d][m]`, `profile[m]`, `terminal[g]` for `g` in the
/// grammar carrier `0..terminal.len()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Observer {
    pub initial: usize,
    pub update: Vec<Vec<usize>>,
    pub profile: Vec<u64>,
    pub context: Vec<WordContext>,
    pub terminal: Vec<GenesisTerm>,
}

/// Lean `historyUpdate`: the head of the word is processed first.
pub fn history_update(update: &[Vec<usize>], word: &[usize], state: usize) -> Res<usize> {
    let mut m = state;
    for &d in word {
        let row = update.get(d).ok_or("distinction outside carrier refused")?;
        m = row.get(m).copied().ok_or("memory state outside carrier refused")?;
    }
    Ok(m)
}

impl Observer {
    pub fn new(
        initial: usize,
        update: Vec<Vec<usize>>,
        profile: Vec<u64>,
        context: Vec<WordContext>,
        terminal: Vec<GenesisTerm>,
    ) -> Res<Self> {
        let memory = profile.len();
        if initial >= memory {
            return Err("initial memory outside carrier refused");
        }
        for row in &update {
            if row.len() != memory {
                return Err("update table shape refused");
            }
            check_table(row, memory)?;
        }
        for c in &context {
            check_table(&c.letters(), update.len())?;
        }
        Ok(Self { initial, update, profile, context, terminal })
    }
    pub fn memory(&self) -> usize {
        self.profile.len()
    }
    pub fn distinctions(&self) -> usize {
        self.update.len()
    }
    /// Lean `reached`.
    pub fn reached(&self, word: &[usize]) -> Res<usize> {
        history_update(&self.update, word, self.initial)
    }
    /// Lean `historyProfile`.
    pub fn history_profile(&self, word: &[usize]) -> Res<u64> {
        Ok(self.profile[self.reached(word)?])
    }
    /// `reach_presentation_onto`: for each memory state, a shortest word that
    /// reaches it from `initial`, or `None` when it is not reachable. The
    /// `Some` entries are the carrier of Lean `Reachable`.
    pub fn reachable(&self) -> Vec<Option<Vec<usize>>> {
        let mut word: Vec<Option<Vec<usize>>> = vec![None; self.memory()];
        word[self.initial] = Some(Vec::new());
        let mut queue = VecDeque::from([self.initial]);
        while let Some(m) = queue.pop_front() {
            for d in 0..self.distinctions() {
                let next = self.update[d][m];
                if word[next].is_none() {
                    let mut longer = word[m].clone().unwrap_or_default();
                    longer.push(d);
                    word[next] = Some(longer);
                    queue.push_back(next);
                }
            }
        }
        word
    }
    /// `O1Criterion`: two histories with different profiles. Exact.
    pub fn o1_witness(&self) -> Option<(Vec<usize>, Vec<usize>)> {
        let words: Vec<(usize, Vec<usize>)> = self
            .reachable()
            .into_iter()
            .enumerate()
            .filter_map(|(m, w)| w.map(|w| (m, w)))
            .collect();
        for (i, (m, left)) in words.iter().enumerate() {
            for (k, right) in &words[..i] {
                if self.profile[*m] != self.profile[*k] {
                    return Some((right.clone(), left.clone()));
                }
            }
        }
        None
    }
    fn words_up_to(&self, max_len: usize) -> Res<Vec<Vec<usize>>> {
        let mut words = Vec::new();
        for len in 0..=max_len {
            words.extend(all_maps(len, self.distinctions())?);
        }
        Ok(words)
    }
    /// A failure `(c, left, right)` of `StateContextCompatible` among words of
    /// length at most `max_len`.
    pub fn context_incompatibility(&self, max_len: usize) -> Res<Option<(usize, Vec<usize>, Vec<usize>)>> {
        let words = self.words_up_to(max_len)?;
        for (c, rho) in self.context.iter().enumerate() {
            for (i, left) in words.iter().enumerate() {
                for right in &words[..i] {
                    if self.reached(left)? == self.reached(right)?
                        && self.reached(&rho.apply(left))? != self.reached(&rho.apply(right))?
                    {
                        return Ok(Some((c, right.clone(), left.clone())));
                    }
                }
            }
        }
        Ok(None)
    }
    /// `unique_reachable_context_adapter_iff`, on words up to `max_len`: the
    /// adapted context `adapted[c][m]` on reachable memory states (`None` on
    /// unreachable ones). Refused when a context does not preserve
    /// reached-state fibres on those words.
    pub fn reachable_context_adapter(&self, max_len: usize) -> Res<Vec<Vec<Option<usize>>>> {
        if self.context_incompatibility(max_len)?.is_some() {
            return Err("context does not descend to reachable memory: refused");
        }
        let words = self.words_up_to(max_len)?;
        let mut adapted = vec![vec![None; self.memory()]; self.context.len()];
        for (c, rho) in self.context.iter().enumerate() {
            for word in &words {
                adapted[c][self.reached(word)?] = Some(self.reached(&rho.apply(word))?);
            }
        }
        Ok(adapted)
    }
    /// A witness `(c, left, right)` of `O2Criterion` among words of length at
    /// most `max_len`.
    pub fn o2_witness(&self, max_len: usize) -> Res<Option<(usize, Vec<usize>, Vec<usize>)>> {
        let words = self.words_up_to(max_len)?;
        for (c, rho) in self.context.iter().enumerate() {
            for (i, left) in words.iter().enumerate() {
                for right in &words[..i] {
                    if self.history_profile(left)? == self.history_profile(right)?
                        && self.history_profile(&rho.apply(left))?
                            != self.history_profile(&rho.apply(right))?
                    {
                        return Ok(Some((c, right.clone(), left.clone())));
                    }
                }
            }
        }
        Ok(None)
    }
}

/// Lean `TypedLayers`. The evaluator and the policy are optional paid target
/// layers; the source-only adapter leaves both absent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypedLayers {
    pub memory_initial: usize,
    pub memory_update: Vec<Vec<usize>>,
    pub memory_readout: Vec<u64>,
    pub input_contexts: Vec<WordContext>,
    pub grammar_terminal: Vec<GenesisTerm>,
    pub evaluator: Option<u64>,
    pub policy: Option<Vec<u64>>,
}

impl TypedLayers {
    /// Lean field `historyReaccess`.
    pub fn history_reaccess(&self, word: &[usize]) -> Res<usize> {
        history_update(&self.memory_update, word, self.memory_initial)
    }
    /// Lean field `presentationReport`.
    pub fn presentation_report(&self, word: &[usize]) -> Res<u64> {
        let m = self.history_reaccess(word)?;
        self.memory_readout.get(m).copied().ok_or("memory state outside carrier refused")
    }
}

/// Lean `adaptOriginal`.
pub fn adapt_original(observer: &Observer) -> TypedLayers {
    TypedLayers {
        memory_initial: observer.initial,
        memory_update: observer.update.clone(),
        memory_readout: observer.profile.clone(),
        input_contexts: observer.context.clone(),
        grammar_terminal: observer.terminal.clone(),
        evaluator: None,
        policy: None,
    }
}

/// Lean `originalFields`.
pub fn original_fields(layers: &TypedLayers) -> Res<Observer> {
    Observer::new(
        layers.memory_initial,
        layers.memory_update.clone(),
        layers.memory_readout.clone(),
        layers.input_contexts.clone(),
        layers.grammar_terminal.clone(),
    )
}

/// Lean `parityObserver`: Bool memory, one distinction that flips it, the
/// identity profile, one context and a one-symbol grammar.
pub fn parity_observer(context: WordContext, terminal: GenesisTerm) -> Observer {
    Observer {
        initial: 0,
        update: vec![vec![1, 0]],
        profile: vec![0, 1],
        context: vec![context],
        terminal: vec![terminal],
    }
}

/// Lean `forgottenHistoryContext`.
pub fn forgotten_history_context() -> WordContext {
    WordContext::EmptySwitch { on_empty: vec![0], otherwise: Vec::new() }
}
