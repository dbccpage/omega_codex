# Neuro-Symbolic Schema: Proto-Atomspace

**Objective:** Host a Knowledge Graph responsible for "Active Inference" and "Symmetry Checking."
**Reference:** MeTTa / OpenCog Hyperon.

## 1. Concept

The **Atomspace** is the "Territory." It stores:

* **Nodes (Atoms):** Concepts, Predicates, Operators.
* **Links (Edges):** Relationships, Evaluations, Inheritance.

## 2. Postgres Schema Design (Proto-Atomspace)

We will use a Relational verification of Graph logic until Hyperon is integrated.

### Table: `atomspace.nodes`

| Column | Type | Description |
|---|---|---|
| `id` | UUID | Unique Atom ID |
| `name` | VARCHAR | "Isosceles", "Energy", "Theorem_X" |
| `type` | VARCHAR | `ConceptNode`, `PredicateNode`, `NumberNode` |
| `tv_mean` | FLOAT | Truth Value Mean (0.0 - 1.0) |
| `tv_confidence` | FLOAT | Truth Value Confidence (0.0 - 1.0) |

### Table: `atomspace.links`

| Column | Type | Description |
|---|---|---|
| `id` | UUID | Unique Link ID |
| `source_id` | UUID | Origin Node |
| `target_id` | UUID | Destination Node |
| `type` | VARCHAR | `InheritanceLink`, `EvaluationLink`, `SimilarityLink` |
| `weight` | FLOAT | Strength of association |

## 3. Neuro-Symbolic Operations

* **Symmetry Audit:** `SELECT * FROM links WHERE type = 'Conservation'`.
* **Cartographer Check:** verify that every `ConceptNode` in the DB has a matching `Definition` in the Lesson Markdown.

## 4. Migration Plan

Eventually, this SQL structure will be exported to `.metta` files for processing by the Hyperon interpreter.
