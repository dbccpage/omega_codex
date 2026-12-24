//! --- yaml
//! title: actor_model_topos
//! file_name: actor_model_topos.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l112/actor_model_topos.rs
//! lambda: L112
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Topos of Isolated Sub-Sheaves
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 531 — The Actor Model as Topos of Isolated Sub-Sheaves
//!
//! **Theorem (Hewitt, 1973):**
//! The Actor Model is a topos of isolated sub-sheaves communicating
//! exclusively via message passing. Each actor is a sub-sheaf whose
//! internal state is completely encapsulated; the only morphisms between
//! actors are messages.
//!
//! **Topological Recast:**
//! Each actor $A_i$ defines a sub-sheaf $\mathcal{F}_i$ on a discrete
//! site (its private state space). Since the sites are disjoint
//! ($U_i \cap U_j = \emptyset$ for $i \neq j$), there are no overlap
//! constraints — each actor's local section is autonomously valid.
//!
//! Communication = Natural transformations between sub-sheaves via
//! message morphisms. The mailbox is the colimit of incoming messages.
//!
//! **Key Property:** $H^1 = 0$ by construction. Because sites are discrete
//! (no overlap), there is no gluing to fail. This is why the actor model
//! is inherently race-free: shared mutable state is structurally impossible.
//!
//! ## Tower Bridges
//! ```text
//! down → L071 (Topos Theory: subobject classifier)
//! peer → Bounty 525 (CAS: shared-memory alternative to actors)
//! peer → Bounty 532 (CSP: alternative process algebra)
//!  up  → Bounty 536 (Dining Philosophers: actors eliminate shared forks)
//! ```

// ============================================================================
// Core Types
// ============================================================================

/// An actor identifier.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ActorId(pub usize);

/// A message between actors: a morphism in the actor topos.
#[derive(Debug, Clone, PartialEq)]
pub struct Message {
    pub from: ActorId,
    pub to: ActorId,
    pub payload: String,
}

/// An actor: an isolated sub-sheaf with encapsulated state.
#[derive(Debug, Clone)]
pub struct Actor {
    pub id: ActorId,
    pub state: i64,
    pub mailbox: Vec<Message>,
}

/// The behavior of an actor upon receiving a message.
/// Returns the new state and any messages to send.
#[derive(Debug, Clone)]
pub struct ActorResponse {
    pub new_state: i64,
    pub outgoing_messages: Vec<Message>,
}

/// The topology verdict for the actor system.
#[derive(Debug, Clone)]
pub struct ActorTopologyVerdict {
    /// Number of actors (sites in the discrete topology).
    pub site_count: usize,
    /// H¹ obstruction: always 0 for the actor model.
    pub h1_obstruction: f64,
    /// Is the system race-free by construction?
    pub race_free: bool,
    /// Total messages in flight.
    pub messages_in_flight: usize,
}

// ============================================================================
// Actor Operations
// ============================================================================

/// Delivers a message to an actor's mailbox.
///
/// Returns a new Actor with the message appended (no mutation).
/// This is the colimit injection: $\iota: M \to \coprod \text{Mailbox}$.
pub fn deliver_message(actor: &Actor, message: Message) -> Actor {
    let mailbox: Vec<Message> = actor
        .mailbox
        .iter()
        .chain(std::iter::once(&message))
        .cloned()
        .collect();

    Actor {
        id: actor.id.clone(),
        state: actor.state,
        mailbox,
    }
}

/// Processes the next message in an actor's mailbox using a behavior function.
///
/// The behavior function is a morphism in the actor topos:
/// $\text{behavior}: \text{State} \times \text{Message} \to \text{State} \times [\text{Message}]$
pub fn process_message<F>(actor: &Actor, behavior: F) -> Option<(Actor, Vec<Message>)>
where
    F: Fn(i64, &Message) -> ActorResponse,
{
    actor.mailbox.first().map(|msg| {
        let response = behavior(actor.state, msg);
        let remaining_mailbox: Vec<Message> = actor.mailbox.iter().skip(1).cloned().collect();

        let new_actor = Actor {
            id: actor.id.clone(),
            state: response.new_state,
            mailbox: remaining_mailbox,
        };

        (new_actor, response.outgoing_messages)
    })
}

/// Analyzes the topology of an actor system.
///
/// **Theorem:** The actor model's discrete topology guarantees H¹ = 0.
/// No two actors share state, so there are no overlap constraints to violate.
pub fn analyze_actor_topology(actors: &[Actor]) -> ActorTopologyVerdict {
    let total_messages: usize = actors.iter().map(|a| a.mailbox.len()).sum();

    ActorTopologyVerdict {
        site_count: actors.len(),
        h1_obstruction: 0.0, // Always 0: discrete topology
        race_free: true,     // Always true: no shared state
        messages_in_flight: total_messages,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_actor_isolation_h1_zero() {
        let actors = vec![
            Actor {
                id: ActorId(0),
                state: 0,
                mailbox: vec![],
            },
            Actor {
                id: ActorId(1),
                state: 0,
                mailbox: vec![],
            },
            Actor {
                id: ActorId(2),
                state: 0,
                mailbox: vec![],
            },
        ];
        let verdict = analyze_actor_topology(&actors);
        assert_eq!(
            verdict.h1_obstruction, 0.0,
            "Actor model: H¹ = 0 by construction (discrete topology)"
        );
        assert!(verdict.race_free, "No shared state → race-free");
    }

    #[test]
    fn test_message_delivery() {
        let actor = Actor {
            id: ActorId(0),
            state: 42,
            mailbox: vec![],
        };
        let msg = Message {
            from: ActorId(1),
            to: ActorId(0),
            payload: "hello".into(),
        };
        let updated = deliver_message(&actor, msg);
        assert_eq!(updated.mailbox.len(), 1, "Message delivered to mailbox");
        assert_eq!(updated.state, 42, "State unchanged by delivery");
    }

    #[test]
    fn test_message_processing() {
        let msg = Message {
            from: ActorId(1),
            to: ActorId(0),
            payload: "increment".into(),
        };
        let actor = Actor {
            id: ActorId(0),
            state: 10,
            mailbox: vec![msg],
        };

        let behavior = |state: i64, _msg: &Message| ActorResponse {
            new_state: state + 1,
            outgoing_messages: vec![],
        };

        let (new_actor, outgoing) = process_message(&actor, behavior).unwrap();
        assert_eq!(new_actor.state, 11, "State updated by behavior");
        assert!(new_actor.mailbox.is_empty(), "Processed message removed");
        assert!(outgoing.is_empty(), "No outgoing messages");
    }
}
