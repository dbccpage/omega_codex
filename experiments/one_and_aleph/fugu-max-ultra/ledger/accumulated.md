# Accumulated mathematical ledger

Controller record. Blocks are copied from model responses. The controller does not add mathematical claims.


# Round 1

## fugu-max-v1.0

```ledger
{
  "admitted_primitives": [
    "One witnessed distinction, witness constant a (the initial data; not derived)",
    "L: total unary operation (lift)",
    "F: unary operation (forget), partial, defined exactly on im(L)",
    "Law (Λ): F(L x) = x for all x",
    "Ground principle (G): a ∉ im(L); carrier generated from atoms by L and defined F-terms"
  ],
  "derived_structures": [
    "Injectivity of L (T1)",
    "Free grounded calculus on one witness ≅ (ℕ, succ, partial pred) (T3)",
    "Structural induction on lift-depth (metatheoretic, on term structure)",
    "Necessity of infinitude: any grounded model of (Λ) is infinite (T5)"
  ],
  "necessity_witnesses": [
    "Element F(a) = (0,1) in the free total variety model (ℕ², bouncing F): forgetting below ground creates witnesses → necessitates (G)",
    "The pair {a, L a} under total forget: F(a) = F(L a) = a → annihilation of a witnessed distinction → Retention Obstruction",
    "Normal forms Lⁿ(atom) only: the distinction (a, L a) cannot be reified as an object → expressivity obstruction, candidate necessity witness for pairing"
  ],
  "successful_erasures": [
    "Total forget replaced by partial forget: erases ex nihilo generation of T2 without adding laws"
  ],
  "rejected_erasures": [
    "Erasing (G): restores the ℕ² creation model; rejected",
    "Making total F injective: impossible with (G) by T4; rejected",
    "Adding law L(F x) = x: not forced; the free partial model refutes its necessity (F undefined at ground)"
  ],
  "counterexamples": [
    "ℤ-chain L(n)=n+1, F(n)=n−1 and 2-cycle L=F=swap: refute 'F∘L=id + L≠id ⟹ F non-injective' (C1)",
    "Shift model L(n)=n+1, F(0)=1, F(n+1)=n: refutes 'truncation F(a)=a is forced among total ground conventions' (C2); shows ground behavior of total F underdetermined",
    "Free total variety model ℕ² with bouncing F: refutes 'bare law (Λ) alone yields a grounded/inert calculus'"
  ],
  "surviving_conjectures": [
    "RETENTION: under a state-transition reading, safe forgetting forces a duplication/context operation (resolution R2)",
    "A composition/pairing structure may be forced by the expressivity obstruction, but cheaper resolutions (e.g. deriving a second atom) must be attempted and eliminated first",
    "Whether arithmetic operations on the emerged ℕ-carrier can be forced by later obstructions (currently: carrier only, no algebra)"
  ],
  "unresolved_metatheoretical_commitments": [
    "Metatheory uses finite syntax, rewriting, Newman's lemma, Birkhoff-style equational reasoning, and model constructions (ℤ, ℕ², shift) for refutation; the calculus cannot state any of these",
    "Infinitude (T5) is metatheoretic; the calculus cannot internally express 'infinite'",
    "Choice of partial vs total forget: partial adopted as free/minimal; the correct totalization (truncation vs shift vs other) is OPEN and not separated by any derived principle",
    "State-transition vs persistent (functional) reading of the calculus is undecided; T4 shows they diverge"
  ],
  "claims": [
    {"statement": "In any model of F∘L=id, L is injective.", "status": "PROVED"},
    {"statement": "The free total model of the variety F∘L=id on one generator is ℕ²-shaped with F bouncing at the ground, i.e. forgetting below ground creates fresh witnesses.", "status": "PROVED"},
    {"statement": "With partial F (defined on im L) and the ground principle, the free calculus on one witness is isomorphic to (ℕ, succ, partial pred).", "status": "PROVED"},
    {"statement": "Any model of F∘L=id containing a ground element (not in im L) is infinite; groundedness forces ℵ₀-shape of the generated component.", "status": "PROVED"},
    {"statement": "In any total grounded model of F∘L=id, F is non-injective; the witnessed distinction (a, L a) is annihilated by one forget.", "status": "PROVED"},
    {"statement": "All finite total models of F∘L=id are exactly the permutation models (F = L⁻¹); none is grounded.", "status": "CHECKED"},
    {"statement": "Claim C1: F∘L=id with L≠id forces F non-injective.", "status": "REFUTED"},
    {"statement": "Claim C2: among total ground conventions, truncation F(a)=a is forced.", "status": "REFUTED"},
    {"statement": "The current calculus cannot reify the distinction between a and L a as an object (no pairing in normal forms).", "status": "PROVED"},
    {"statement": "RETENTION conjecture: under a state-transition reading, no-loss forces a duplication/context operation.", "status": "CONJECTURE"},
    {"statement": "Arithmetic (addition, multiplication) on the emerged ℕ-carrier is derivable from the calculus.", "status": "OPEN"},
    {"statement": "Finite quantum mechanics is faithfully reconstructible in this calculus without an external container.", "status": "OPEN"},
    {"statement": "A second independent atom is derivable (rather than only assumable) within the calculus.", "status": "OPEN"}
  ]
}
```


## fugu-ultra-v2.0

```ledger
{
  "admitted_primitives": [
    "External metatheory with finite sets, functions, equality, finite words, cardinal arithmetic, and ordinary proof; none is claimed to be derived internally.",
    "A raw presentation consisting of endpoint expressions a and b, a primitive judgment a#b, and operation symbols L and F.",
    "For the open transformational branch, every unequal pair is assumed potentially witnessable and lawful maps are interpreted as equality-reflecting.",
    "For the recovery branch, F composed with L equals the identity is admitted rather than derived.",
    "For the contextual branch, a set of observations and a composition-closed monoid of future contexts are externally specified.",
    "For the internal-witness branch, same-carrier totality, symmetry, injectivity, and freshness of the witness operation are additional assumptions.",
    "Recoverability w(x,w(x,y))=y is an additional assumption used only for the Steiner-system result."
  ],
  "derived_structures": [
    {
      "structure": "Inverse lift/forget pair",
      "derivation": "A split forget map that reflects equality is an isomorphism."
    },
    {
      "structure": "Finite permutation dynamics",
      "derivation": "Open-future transformational no-loss makes every finite lawful endomap injective and hence bijective."
    },
    {
      "structure": "Jointly faithful views",
      "derivation": "Under an observational semantics, injectivity of x mapped to (Lx,Fx) is sufficient and is strictly weaker than componentwise injectivity."
    },
    {
      "structure": "Contextual equivalence",
      "derivation": "Closure under future contexts is required to prevent a later context from distinguishing an erased pair."
    },
    {
      "structure": "Interval of lawful quotient kernels",
      "derivation": "For a fixed contextual policy, lawful deterministic kernels are exactly the equivalence relations between equality and contextual equivalence."
    },
    {
      "structure": "Free word algebra",
      "derivation": "With no equations, unary contexts are finite words in L and F and compose by concatenation."
    },
    {
      "structure": "One-sided normal-form calculus",
      "derivation": "Under FL=1, words have unique normal forms L^m F^n."
    },
    {
      "structure": "Inverse-word calculus",
      "derivation": "Complete no-loss plus FL=1 derives LF=1, giving integer-exponent normal forms."
    },
    {
      "structure": "Finite provenance lower bound",
      "derivation": "A side record must distinguish every member of each fibre of a forgetful map."
    },
    {
      "structure": "Conditional Steiner triple system",
      "derivation": "Same-carrier symmetric fresh witnessing plus endpoint recoverability makes every pair belong to a unique triple."
    }
  ],
  "necessity_witnesses": [
    "The one-to-two split map L(*)=0 and F(0)=F(1)=* is the smallest target-level split-but-lossy example.",
    "If the initial distinction must be in the source, X={0,1}, Y={0,1,2}, L=(0,1), F=(0,1,0) is the smallest finite split-but-lossy example.",
    "L=id and F=swap on two states shows that no-loss does not derive FL=id.",
    "The three-state maps L=(0,0,1) and F=(0,1,1) have an injective paired view although neither component is injective.",
    "The observation o=(0,0,1) and idempotent context g=(0,2,2) show that current observational equivalence need not survive future contexts.",
    "A fibre of size m requires at least m record labels.",
    "The quotient of two swapped points to one point has no symmetry-invariant representative.",
    "Six unordered pairs cannot inject into a four-state carrier, giving the finite internal-witness cap.",
    "A qubit has uncountably many rays while a finite-term language over a countable alphabet is countable."
  ],
  "successful_erasures": [
    "Cancellation of FL after the recovery equation has been admitted.",
    "Cancellation of both FL and LF after complete no-loss derives invertibility.",
    "Erasure of contextual-equivalence representatives for a fixed composition-closed future policy.",
    "Elimination of F from the signature when it is provably the inverse of L.",
    "Erasure of deterministic functionality by relational denotation, provided a power object is introduced."
  ],
  "rejected_erasures": [
    "Any noninjective transformational forget operation under open-ended future witnessability.",
    "A quotient based only on present observations when admissible future contexts may expand.",
    "Discarding provenance while demanding arbitrary later refinement of a collapsed fibre.",
    "Selecting a canonical representative for every quotient without extra order, rewriting, choice, or symmetry breaking.",
    "Treating same-carrier internal witnesses, symmetry, freshness, or recoverability as consequences of the primitive witnessed distinction.",
    "Treating minimum cardinality, ordinary initiality, and embedding-initiality as interchangeable meanings of least."
  ],
  "counterexamples": [
    "The two nonisomorphic two-state models with identity operations and transposition operations refute uniqueness of a minimum-cardinality inverse model.",
    "There is no initial object among distinction-preserving embeddings into both the identity and transposition models.",
    "The identity/swap model refutes derivability of FL=id from injectivity.",
    "The selective-witness two-to-three model refutes the implication from preservation of declared witnesses to injectivity.",
    "The natural-number successor and clipped predecessor satisfy FL=id but collapse 0 and 1.",
    "The three-state joint-view model refutes the assertion that every individually lossy view destroys total information.",
    "The three-state observation/context model refutes quotienting by present observations alone.",
    "The relational three-to-two example refutes the assertion that every lossless denotation must be an injective function, while explicitly importing a power object.",
    "The two-element flat models refute any unconditional claim that an internal three-state witness algebra is forced.",
    "The finite models and countability argument refute forced emergence of formal mathematics or standard qubit mechanics."
  ],
  "surviving_conjectures": [],
  "unresolved_metatheoretical_commitments": [
    "Whether a witness is a proposition, proof object, observation, morphism, token, or state.",
    "Whether witnessed distinction entails metatheoretic inequality and whether apartness is tight, symmetric, or decidable.",
    "Whether lift and forget are transformations, simultaneous views, typed maps between levels, relations, or rewrite steps.",
    "Which future witnesses, observations, and contexts are admissible.",
    "Whether witnesses inhabit the state carrier, a separate sort, or only the metatheory.",
    "Which notion of least is intended: cardinal minimum, initial object, embedding-initial object, minimum signature, or resource optimum.",
    "What internal, external, and container mean.",
    "Whether faithful reconstruction means syntactic encoding, internal interpretation, or one-representation-per-semantic-state extensionality.",
    "Which meaning of finite quantum mechanics is intended.",
    "Whether dynamic witness expansion has a canonical optimal provenance construction.",
    "Whether the proposed Lean code compiles and the Python checker executes successfully."
  ],
  "claims": [
    {
      "statement": "The raw language does not specify enough structure to define a unique least model.",
      "status": "OPEN"
    },
    {
      "statement": "Under open transformational future witnessability, no-loss is exactly injectivity.",
      "status": "PROVED"
    },
    {
      "statement": "Every lawful endomap on a finite open-future carrier is a permutation.",
      "status": "PROVED"
    },
    {
      "statement": "Preservation of an incomplete declared witness relation implies injectivity.",
      "status": "REFUTED"
    },
    {
      "statement": "Joint observational faithfulness is strictly weaker than componentwise injectivity, with a minimal three-state separator.",
      "status": "PROVED"
    },
    {
      "statement": "F composed with L equals the identity follows merely from no-loss or from the operation names.",
      "status": "REFUTED"
    },
    {
      "statement": "A split forget map that reflects equality is an isomorphism.",
      "status": "PROVED"
    },
    {
      "statement": "Recovery plus complete open-future no-loss permits genuine erasure.",
      "status": "REFUTED"
    },
    {
      "statement": "The displayed one-to-two and two-to-three split-loss tables satisfy their stated equations and collisions.",
      "status": "CHECKED"
    },
    {
      "statement": "Minimum cardinality does not determine a unique inverse lift/forget model.",
      "status": "PROVED"
    },
    {
      "statement": "There is no initial inverse model under distinction-preserving embeddings.",
      "status": "PROVED"
    },
    {
      "statement": "Under ordinary homomorphisms, the free inverse model on two named generators is {a,b} times the integers.",
      "status": "PROVED"
    },
    {
      "statement": "Contextual equivalence is the coarsest quotient preserving a fixed composition-closed family of future observations.",
      "status": "PROVED"
    },
    {
      "statement": "The three-state future-context table invalidates a quotient based only on current observations.",
      "status": "CHECKED"
    },
    {
      "statement": "A side record making a finite forgetful view injective needs at least the maximum fibre size, and this bound is tight.",
      "status": "PROVED"
    },
    {
      "statement": "Lossless relational denotation is equivalent to injectivity into a power set, with capacity at most 2 to the power |X|.",
      "status": "PROVED"
    },
    {
      "statement": "Without equations, the free unary calculus has finite-word normal forms and concatenation composition.",
      "status": "PROVED"
    },
    {
      "statement": "Under FL=1, words have unique normal forms L^m F^n with the displayed composition law.",
      "status": "PROVED"
    },
    {
      "statement": "FL=1 alone prevents loss of all future distinctions.",
      "status": "REFUTED"
    },
    {
      "statement": "Under complete no-loss and FL=1, integer-exponent normal forms are valid.",
      "status": "PROVED"
    },
    {
      "statement": "Same-carrier injective witnessing of every unordered pair is forced by the primitive witnessed distinction.",
      "status": "ASSUMED"
    },
    {
      "statement": "A finite carrier with an injective internal witness for every unordered pair has at most three elements.",
      "status": "PROVED"
    },
    {
      "statement": "Under internality, injectivity, symmetry, and weak freshness, the unique finite model has three elements.",
      "status": "PROVED"
    },
    {
      "statement": "Under symmetric fresh endpoint-recoverable internal witnessing, finite cardinalities are congruent to 1 or 3 modulo 6.",
      "status": "PROVED"
    },
    {
      "statement": "The modulo-6 restriction follows from witnessed distinction alone.",
      "status": "REFUTED"
    },
    {
      "statement": "Under directed injective weakly fresh internal witnessing, no finite model exists.",
      "status": "PROVED"
    },
    {
      "statement": "In the flat unary signature every term depends on at most one free variable.",
      "status": "PROVED"
    },
    {
      "statement": "Formal mathematics is forced by witnessed distinction, lift, and forget.",
      "status": "REFUTED"
    },
    {
      "statement": "A finite-term countable calculus can assign a distinct internal term to every standard qubit ray.",
      "status": "REFUTED"
    },
    {
      "statement": "The partition lattice of candidate erasures automatically supplies finite-dimensional quantum logic.",
      "status": "REFUTED"
    },
    {
      "statement": "Standard finite-dimensional quantum mechanics is forced by the primitive calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "The no-external-container requirement has a sufficiently precise general mathematical definition in the present brief.",
      "status": "OPEN"
    },
    {
      "statement": "The Lean and Python artifacts have been executed successfully.",
      "status": "OPEN"
    }
  ]
}
```

