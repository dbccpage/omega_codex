--- yaml
title: operations
file_name: operations.md
file_location: ~/anomalon_kernel/docs/autop/autopdb/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: c433f1714de1789bfb6d3b152d2a3431f9b54ba359131eb9d393c9c01f7aa53c
version: 1
---
# Auto-PDB Operations: The Geometry of Data Retrieval
*Translating SQL Set Theory into Sheaf Theory*

In Auto-PDB, data is not a collection of flat sets; it is an interconnected **Sheaf** over a base topological space. SQL operations are reconstructed as geometric morphisms, filtrations, and functorial mappings. There is no concept of a "row" traversing over "time." There are only structural projections and constraints binding the geometry.

---

## 1. Core Projections and Restrictions (The Fundamental Morphisms)

### SELECT & COLUMN (Projection $p_*$)
A `SELECT` is not a retrieval command. It is a **pushforward functor** ($p_*$). You are restricting the total tangent space of a Sheaf down to a sub-manifold of specific local sections.
```atpdb
// SQL: SELECT Name, Age FROM Users
morphism ProjectUsers<U: Users> : U → (U.Name ⊗ U.Age);
```

### FROM (Base Space Registration)
`FROM` defines the base topological space upon which the Sheaf is constructed. It instantiates the domain of the functor.
```atpdb
// Base space instantiation is implicit in the type definition of the morphism domain
domain U : Sheaf<Users>;
```

### WHERE (Cohomological Restriction / Filtration)
A `WHERE` clause is a **filtration** of the topological space. It defines a boundary condition that severs parts of the manifold.
```atpdb
// SQL: WHERE Age > 18
filtration AdultBoundary<U: Users> : restrict(U) {| U.Age > 18_simplex |};
```

---

## 2. Geometric Intersections (JOINs)

Joins are not nested loops. They are **Fiber Products** (pullbacks) in category theory. 

### CROSS JOIN (Tensor Product)
The unchecked multiplication of two spaces.
```atpdb
// SQL: FROM A CROSS JOIN B
manifold Cross<A, B> := A ⊗ B;
```

### INNER JOIN (Fiber Product / Pullback)
A tensor product restricted by an equivalence class along a shared boundary.
```atpdb
// SQL: FROM A INNER JOIN B ON A.id = B.a_id
manifold InnerJoin<A, B> := pullback(A → SharedBoundary ← B);
```

### OUTER JOINS (Left, Right, Full)
These represent **Sheaf Extensions** (pushouts) where missing data points are computationally bounded by $\emptyset$ (Null).
*   **LEFT OUTER:** Extending the pullback to ensure the entire domain geometry covers the codomain.
*   **FULL OUTER:** Symmetrical extension covering both domain and codomain boundaries.
```atpdb
// SQL: LEFT OUTER JOIN
manifold LeftOuter<A, B> := pushout_extension(A, pullback(A, B)); 
```

### LATERAL (Dependent Fibration)
A `LATERAL` join is a **dependent fibration**. The geometry of the right manifold dynamically bends based on the structural points of the left manifold.
```atpdb
// SQL: FROM A CROSS APPLY F(A.id)
fibration LateralCurve<A> : A → Bundle(F);
```

### SEMI & ANTI-SEMI JOIN (Existence Obstructions)
These do not return data from the right table. They are purely tests of geometric intersection ($b_0 \neq 0$).
*   **SEMI:** The sub-manifold of $A$ that successfully intersects $B$.
*   **ANTI-SEMI:** The sub-manifold of $A$ where intersection with $B$ is a topological vacuum.
```atpdb
// SQL: WHERE EXISTS (SELECT 1 FROM B WHERE A.id = B.a_id)
filtration SemiRestriction<A, B> : restrict(A) {| intersection(A, B) != ∅ |};
```

---

## 3. Topologies of Aggregation

### GROUP BY (Quotient Space Construction)
`GROUP BY` does not sort lines. It collapses the manifold along equivalence classes, creating a **Quotient Topology**.
```atpdb
// SQL: GROUP BY DepartmentId
quotient_topology DeptEquivalence<U: Users> := U / ~U.DepartmentId;
```

### HAVING (Quotient Filtration)
A `HAVING` clause is simply a `WHERE` (filtration) applied *after* the quotient space is constructed.
```atpdb
// SQL: HAVING COUNT(Id) > 5
filtration GroupBoundary<Q: DeptEquivalence> : restrict(Q) {| lebesgue_measure(Q.Elements) > 5_simplex |};
```

### ORDER BY (Metric Imposition)
Geometries are inherently unordered. `ORDER BY` imposes an artificial **metric tensor** over the resulting manifold to dictate how it is mapped into 1D linear output space.
```atpdb
// SQL: ORDER BY CreatedAt DESC
metric_tensor TimeOrdering<U: Users> := impose_gradient(U.CreatedAt, direction=descending);
```

### LIMIT / TOP (Space Truncation)
This must live "above" the projections. It physically truncates the computational manifold, guaranteeing a hard ceiling on topological expanse.
```atpdb
// SQL: TOP 10
truncation Ceiling<U> : bound_expanse(U, limit=10_simplex);
```

---

## 4. Fundamental Structures

### DATABASE (The Universe) & SCHEMA (The Cohomology Group)
*   **DATABASE:** The absolute `Universe` structure bound to a specific physical hardware topology.
*   **SCHEMA:** A `CohomologyGroup`. A bounded sub-space governing interaction rules.

### TABLE (The Sheaf) & VIEW (The Functor)
*   **TABLE:** The absolute `Sheaf` storing persistent geometric data.
*   **VIEW:** A pure `Functor`. A persistent mathematical mapping producing a Virtual Sheaf.
```atpdb
functor ActiveUsers : Users → (Users | Users.IsActive == 1_simplex);
```

### SYNONYM / OBJECT (Homotopic Equivalences)
A synonym simply declares that two names map to the identical underlying geometric object (Homotopy).

### INT | BIGINT | UUID | VARCHAR | DATETIME | ETC. (Base Simplices)
These are 1D boundaries measuring specific concepts:
*   `INT / BIGINT` $\mapsto$ `1_simplex(Discrete)`
*   `FLOAT / DECIMAL` $\mapsto$ `1_simplex(Continuous)`
*   `VARCHAR` $\mapsto$ `String_Sheaf`
*   `DATE / DATETIME` $\mapsto$ `1_simplex(Temporal)`
*   `UUID` $\mapsto$ `Point_Mass(Unique)`
*   `JSON(B)` $\mapsto$ `Fractal_Manifold(Dynamic_Dimension)`

### NULL ($\emptyset$)
The absolute Empty Set. It is not "unknown"; it is the mathematical absence of topology.

---

## 5. Algorithmic Entropy (Mutations)

### UPDATE (Morphism Transition)
A geometric transition shifting points within the manifold. Auto-PDB calculates if this mapping is reversible.
```atpdb
// SQL: UPDATE Users SET Age = 20 WHERE ID = 1
tensor_transition ShiftAge<U: Users> : U ⊗ id=1 ↦ Age=20_simplex;
```

### DELETE & MERGE (Entropy Flows)
As discussed in the language spec, any operation destroying boundaries (DELETE) or collapsing competing states (MERGE) requires an `EntropyFlow` declaration, as it annihilates topological information (Garden of Eden limits).

---

## 6. Access Pathways (The Physics of Retrieval)

### COMMON TABLE EXPRESSION (CTE)
A temporary local sub-sheaf established purely to simplify the curvature of the main mapping equation.

### TABLE-VALUE CONSTRUCTOR (VALUES)
A manually constructed literal polytope defined directly in the syntax.
```atpdb
polytope LiteralData := [ (1_simplex, "A"), (2_simplex, "B") ];
```

### HEAP (Unstructured Space)
A Sheaf with absolutely no internal topological ordering or metric tensor. Retrieval requires scanning the total Lebesgue measure.

### CLUSTERED INDEX (The Absolute Metric)
The physical structural ordering of the base manifold. A table can only have one, as a space can only have one absolute physical geometry.

### NONCLUSTERED / PGVECTOR / GIN INDEX (Auxiliary Fibrations)
These are secondary **Fibrations** (shadow maps) draped over the primary manifold to provide fast-path shortcuts to specific vector intersections.
*   **PGVECTOR:** Enables continuous cosine-similarity mapping against high-dimensional $n$-simplices.
*   **GIN INDEX:** An inverted sheaf mapping individual elements back to their aggregate manifolds.

### FILTERED INDEX (Restricted Fibration)
An Auxiliary Fibration that is first passed through a `Filtration`.

### STATISTIC (Topological Approximations)
Pre-calculated invariants (Betti Numbers, Euler Characteristics, Lebesgue measures) stored structurally to allow the compiler to calculate the cheapest geometric pathway without physically measuring the Manifold at runtime.
