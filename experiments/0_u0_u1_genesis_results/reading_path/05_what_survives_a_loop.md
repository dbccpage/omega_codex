# 05 · What survives a loop?

<!-- markdownlint-configure-file { "MD013": false } -->

Draw three vertices and give the three successive edges signs $+,+,-$. Start with a coin heads up. Turn it over when you cross a minus sign. After zero, one, and two complete laps, what shows? Now reverse the sign on both edges touching any one vertex. Try the laps again.

**Statement.** The product of the signs on the loop survives every change of vertex frames. A negative product needs exactly two states to read the endpoint sign after arbitrarily many laps. A positive product needs one. The product also tells whether any edge flip is needed to make the loop positive. Choosing *which* edge to flip optimally can require more than the product.

**Holds on.** The loop and its signs are fixed. Start at a fixed vertex with a fixed sign. One input symbol means another complete lap. A deterministic state machine must report the current sign from its state alone after each finite history, including the empty history. Its cost is the number of states. In the separate repair problem every edge is editable. Each edit flips a subset of edges, and its cost is the sum of their positive prices.

**Extends.** [Chapter 03](03_when_two_endings_agree.md) asked for a common bit or partner on linked poles. Here we read the action of successive edge signs on a transported sign. The product gives the outcome even when we change the local sign frames. [Sign loop and memory task](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md)

**Counterexample.** Keep the *same* three edge signs and allow all edge flips. Take prices $(1,2,3)$ in one trial and $(3,2,1)$ in another. The negative product and the minimum repair cost 1 agree. The first trial requires flipping edge 1, and the second requires edge 3. Chapter 04's selector criterion explains why that joint report cannot choose the priced action.

**Proof and receipt.** A change of frame $g_v\in\{+1,-1\}$ at vertex $v$ sends the sign on edge $uv$ to $g_u s_{uv}g_v$. In the product around a closed walk, every occurrence of a vertex contributes a frame factor on entry and on exit. The factors cancel in pairs. With product $-1$, the empty history and one lap demand different outputs, so their states must differ. Two states suffice because each lap toggles the sign. With product $+1$, a single state always returns the initial sign. For a negative triangle, precisely the odd-size subsets change the product to positive. Any one flip works. Three flips cost strictly more than any single flip under positive prices. Therefore each price list above has exactly the stated optimizer. The replay exhausts all $8\cdot8$ sign and frame assignments on the triangle and all flip subsets for each price list. [Finite replay](check_slices.py)

The loop witness forces a sign bit for this readout. The repair witness calls for price information when choosing an action. The [residual-to-weight gap](../../../dag/derivations/07_l1_emergence/tfq_0355_stop_at_the_open_residual_to_weight_gap_and_do_not_import_a_hilbert.md) asks where such weights would come from. The prices in this exercise are supplied. Next, see [what a law or a metric supplies](06_what_the_model_supplies.md).
