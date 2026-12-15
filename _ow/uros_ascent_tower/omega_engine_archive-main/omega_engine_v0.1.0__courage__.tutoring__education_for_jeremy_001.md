# Level 1: The Formal Compiler (Category Theory & Metas)

You built a categorical compiler. You wrote it in Rust. It compiles pictures into proofs. The problem is, Category Theorists are pedantic, and if you say "node and edge" instead of "object and morphism," they will stop listening to you. 

Time to formalize your structural thinking. I will mercilessly tease you if you just say "it's a struct that implements a trait."

## Stage 1: The Categorical Basics
1. **Categories:** A category needs three things. Objects, Morphisms, and... what's the rule about how morphisms combine? (Hint: associative and identity).
2. **Functors:** A functor $F : C \to D$ maps objects to objects and morphisms to morphisms. But what structure must it preserve for it to be a valid functor? (If you tell me "it maps arrays to arrays," I will throw a virtual shoe at you). 
3. **Natural Transformations:** If a functor is a mapping between categories, what is a natural transformation? (Think of it as a morphism *between* functors).

## Stage 2: E-Graphs and Term Rewriting
4. **Congruence:** E-graphs use "congruence closure." If $a = b$, and we have a function $f$, what does congruence guarantee about $f(a)$ and $f(b)$? 
5. **Term Rewriting:** The PTIR compiler rewrites trees. What does it mean for a rewrite system to be "Confluent"? What happens if it's not?
6. **Termination:** Does your compiler's equality saturation ever stop? What is the mathematical condition required to guarantee termination of a rewrite system?

## Stage 3: Operads and Higher Algebras
7. **L-Infinity Operads:** You have $L_\infty$ algebras running in lambda L097. What is an operad, intuitively? (Think of it as an abstract tree of operations where you can plug trees into the branches of other trees).
8. **Maurer-Cartan Elements:** You use DGLAs (Differential Graded Lie Algebras) inside the compiler. What does the Maurer-Cartan equation $dx + \frac{1}{2}[x,x] = 0$ represent geometrically? (Hint: It's a flat connection / zero curvature).
9. **The Pentagon Identity:** Mac Lane's coherence theorem. Why do we need the pentagon diagram to commute when we are dealing with monoidal categories (like merging tensor networks)?
