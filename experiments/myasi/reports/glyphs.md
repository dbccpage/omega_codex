# Glyph accountant: three costs for faithful reports

## Plan

Separate three costs and prove exact capacities. A report value is not a glyph. A construction rule is not a glyph.

- (a) More distinguishable report values: a larger set of reports the decoder can tell apart.
- (b) More primitive glyphs: a strictly larger finite alphabet Σ of atomic symbols.
- (c) A richer permitted construction: an operation or framing convention that was not already in the class (longer fixed length, variable length, external boundary, in-band marker convention, ordered pairing).

Working statements, in order:

1. Observation assumption and the single quotient warning.
2. G1. Length-1 reports: capacity = |Σ|; three reports force |Σ| ≥ 3, hence a third glyph when the inherited alphabet has size 2, and only inside this class.
3. G2. Fixed length L: capacity = |Σ|^L by the bijection Σ^L ≅ Σ × Σ^{L-1}. Binary L = 1 gives 2 < 3; binary L ≥ 2 gives 2^L ≥ 4 ≥ 3. Raising a frozen L = 1 to L = 2 is cost (c), not (b).
4. G3. External frame; in-band fresh marker; in-band reserved marker; no observable boundary and no observable length.
5. Apply to the five-cycle, whose faithful report needs exactly 3 report values (conflict-graph theorem, input).
6. Answer list: when a third glyph is required; when existing glyphs suffice; which cost is paid in the four named constructions.

No further relation is imposed on the objects counted below. Equality of those objects is the observation.

## Observation assumption

A glyph alphabet Σ is a finite set of atomic symbols. A construction class K(Σ) is the set of objects that count as permitted reports. Capacity is the number of reports the decoder distinguishes.

The decoder sees the entire constructed object. Distinct permitted objects are distinguishable by equality of those objects, including order and position when the object is a word or a pair, and including externally supplied length or an out-of-band end when the class says those are part of the observation. A word is not a glyph. A pair, a frame, a length, and a marker convention are not glyphs.

We do not quotient the constructed objects by any further relation and we do not assume that an operator Z is the identity; if such a quotient were imposed, the capacity bounds would be upper bounds on the quotient, and could be strictly smaller.

If the class itself identifies two constructions, they contribute one report, not two. Capacity is the cardinality of the set of observed objects, not the cardinality of a syntax that the class then collapses.

## G1. One-glyph reports

Permitted reports are the elements of Σ and nothing else: length-1 words, no repetition, no pairing, no external frame.

**Theorem G1.** Capacity = |Σ|. Therefore any set of 3 distinguishable reports in this class requires |Σ| ≥ 3. If the inherited alphabet satisfies |Σ| = 2, then this class has capacity 2 < 3, and reaching 3 reports inside this same class forces a third glyph. That increase is cost (b). It is forced only inside this construction class.

**Proof.** By the definition of the class, the set of permitted reports is Σ itself. The decoder sees the glyph. Distinct elements of Σ are distinct observations, and every observation in the class is an element of Σ. The identity map is a bijection between glyphs and reports, so the capacity is exactly |Σ|, not merely at most |Σ|.

If there exist 3 distinguishable reports, then |Σ| ≥ 3. Contrapositively, |Σ| ≤ 2 implies capacity ≤ 2 < 3. In particular |Σ| = 2 gives capacity exactly 2, which is short of 3 by exactly 1. The only parameter of this class is the alphabet, so the only change that stays inside the class and raises capacity from 2 to at least 3 is to pass to an alphabet Σ′ with |Σ′| ≥ 3. If Σ is inherited and has size 2, any such Σ′ properly contains a third glyph. Adding that glyph is cost (b).

It is not cost (c): the construction is still "emit one element of the alphabet." It is not the creation of a report value out of nothing; the new primitive symbol is a glyph. The same numerical demand of 3 report values does not force a third glyph in G2 or in externally framed unary words (proved below). So the force is class-relative.

## G2. Fixed-length words

Fix an integer L ≥ 1 that the class already permits. Permitted reports are all words of length exactly L: the set Σ^L of ordered L-tuples with entries in Σ. (Equivalently, all functions from a fixed L-element position set to Σ.)

**Theorem G2.** Capacity = |Σ|^L. This is tight under the observation assumption: every word is distinguishable from every other word if and only if the decoder observes the whole word, including which symbol stands in which position. In particular:

- |Σ| = 2 and L = 1 give capacity 2^1 = 2 < 3.
- |Σ| = 2 and L ≥ 2 give capacity 2^L ≥ 2^2 = 4 ≥ 3.

Thus three report values do not require a third glyph once some L ≥ 2 is permitted on a 2-glyph alphabet. If the class freezes L at 1, then allowing L = 2 is cost (c), not (b): Σ is unchanged and still has size 2.

**Proof.** Proceed by induction on L, via the bijection Σ^L ≅ Σ × Σ^{L-1}.

For L = 1, Σ^1 ≅ Σ, so |Σ^1| = |Σ| = |Σ|^1.

Assume L ≥ 2 and |Σ^{L-1}| = |Σ|^{L-1}. The map

φ: Σ^L → Σ × Σ^{L-1}, φ(a_1, a_2, …, a_L) = (a_1, (a_2, …, a_L))

is a bijection: the inverse sends (b, (c_1, …, c_{L-1})) to (b, c_1, …, c_{L-1}). Therefore

|Σ^L| = |Σ| · |Σ^{L-1}| = |Σ| · |Σ|^{L-1} = |Σ|^L.

Every permitted report is one of these tuples, so capacity ≤ |Σ|^L always, for any subclass of Σ^L. The class here permits every tuple, and the observation is the tuple itself (symbol and position). Distinct tuples differ in at least one coordinate, so they are distinct observations. Hence capacity equals |Σ|^L, not a proper contraction of it.

The parenthetical counting in the claim is the same bijection: |Σ^L| = |Σ × Σ^{L-1}|.

Specialise to |Σ| = 2. Then capacity = 2^L. For L = 1 this is 2, and 2 < 3, which matches G1. For every integer L ≥ 2 one has 2^L ≥ 4, and 4 ≥ 3, so there is room for a 3-element subset of reports. No third glyph is introduced: both symbols of the inherited binary alphabet are reused across positions. Position is structure, not a glyph.

If the class previously allowed only L = 1, the move to L = 2 adds a permitted length and the operation of writing a second coordinate. That is a change of construction, cost (c). It is not cost (b).

Using 3 of the 4 binary words of length 2 still uses no third glyph. The spare word is unused capacity, not a new primitive.

Tightness fails exactly when the decoder does not see the whole word. Examples, not used as hypotheses anywhere above: seeing only the underlying set of symbols identifies distinct words; seeing only the first position factors out the remaining coordinates. Either quotient has size strictly smaller than |Σ|^L whenever |Σ| ≥ 2 and L ≥ 2 and more than one word is allowed. Those quotients are not the class G2.

## G3. Variable length and boundaries

### G3.1 External framing

The decoder is given the length, or an out-of-band end, by a convention that is not a symbol of Σ. The observed object is the word together with that external datum.

**Theorem G3.1.** Let |Σ| = 1 and let Σ = {a}. For each integer N ≥ 1 the N nonempty words a^1, …, a^N, each paired with its externally given length (or each terminated by an out-of-band end that is not a glyph), are N distinct reports. Capacity of nonempty unary words of length at most N is exactly N. As the permitted maximum length increases, this capacity is unbounded: for every integer M there exists a permitted maximum N = M with capacity M.

In particular N ≥ 3 yields at least 3 reports, and N = 3 yields exactly 3. This does not increase Σ. If variable length or external framing was not already permitted, adopting it is cost (c). The demand for 3 values is cost (a). Cost (b) is not paid.

**Proof.** Let the observation of the word of length k be the pair (a^k, k), or the word together with an external end marker that is not an element of Σ. If k ≠ ℓ, then the external data differ, so the observations differ. There are exactly N integers k with 1 ≤ k ≤ N, and each such k occurs. Hence the capacity is exactly N, not N − 1 and not infinity at a frozen N.

No new element of Σ is used: the only glyph is a. The numeral k, or the out-of-band end, is framing, so it is cost (c) when it is a new permission, and it is not a glyph. Choosing N ≥ 3 spends cost (a) up to whatever N the class allows; the fifth-cycle application below needs only 3, so N = 3 is enough.

Unboundedness is the statement ∀M ≥ 1 the class with maximum length M has capacity M, so no single finite bound holds independently of the length cap. At each fixed cap the capacity is finite and exact.

### G3.2 In-band boundary glyph

A marker e occurs in the observed string and is forbidden inside the payload. Payloads have length at most a fixed m ≥ 0. The decoder sees the whole string, so the position of e is visible. Two formats are enough to state the count; either may be fixed by the class. Take the terminal format: reports are strings w e with w a payload word of length ≤ m in which e does not occur. (A leading-marker format is in bijection with this one and has the same capacity.)

**Fresh marker.** e is not in the inherited alphabet. The alphabet in use is Σ ∪ {e}, with e ∉ Σ. That is cost (b): one new glyph. The payload alphabet remains Σ.

**Theorem G3.2 (fresh).** Capacity = ∑_{i=0}^{m} |Σ|^i.

- If q = |Σ| > 1, this equals (q^{m+1} − 1)/(q − 1).
- If |Σ| = 1 and e is the extra marker, this equals m + 1.

**Proof.** Payloads of different lengths lie in disjoint sets Σ^i. Inside one length, G2 gives |Σ^i| words. The empty payload is one word, |Σ^0| = 1, including when one later specialises the payload alphabet to empty in G3.3. The display map w ↦ w e is injective because deleting the final symbol recovers w, and e does not occur in w, so the final symbol really is the marker. Surjectivity onto the permitted set holds by the format. Therefore the number of reports equals the number of payloads, which is the sum.

Geometric series, q > 1: let S = ∑_{i=0}^{m} q^i. Then qS = ∑_{i=1}^{m+1} q^i, so qS − S = q^{m+1} − 1, hence S = (q^{m+1} − 1)/(q − 1).

Unary payload: each of the m + 1 lengths 0, 1, …, m contributes exactly 1^i = 1 word, so the sum is m + 1.

Thresholds against 3, still with a fresh e (so (b) has already been paid) and with the decoder seeing the string:

- q = 1: m + 1 ≥ 3 if and only if m ≥ 2. Then capacity = m + 1, so m = 2 gives exactly 3.
- q = 2: (2^{m+1} − 1)/(2 − 1) = 2^{m+1} − 1 ≥ 3 if and only if m ≥ 1. At m = 1 the capacity is 1 + 2 = 3.
- q ≥ 3: already m ≥ 1 gives 1 + q ≥ 4 ≥ 3. At m = 0 the capacity is 1 < 3 for every q.

Fresh e on an inherited binary alphabet produces a third glyph. That meets 3 reports for every m ≥ 1, but it is not necessary for the five-cycle if some other class (G2 at L ≥ 2, or external unary framing) is permitted. Necessity is class-relative; sufficiency of this particular enrichment is what the count shows.

**Reserved marker.** e is one symbol of an inherited alphabet of size σ ≥ 1. Reserving e means e is not a payload symbol. The payload alphabet is Π = Σ \ {e}, so |Π| = σ − 1. This reservation is a framing convention. It is cost (c) if the class did not already reserve a symbol. It is not, by itself, a new glyph.

**Theorem G3.2 (reserved).** With maximum payload length m, capacity = ∑_{i=0}^{m} (σ − 1)^i, by the same injection w ↦ w e, now with w ∈ ⋃_{i=0}^{m} Π^i.

- If σ − 1 > 1, that is σ ≥ 3, the closed form is ((σ − 1)^{m+1} − 1)/(σ − 2).
- If σ = 2, then |Π| = 1 and capacity = m + 1. This is ≥ 3 if and only if m ≥ 2.
- If σ = 1, reserving the only glyph leaves Π = ∅. Then |Π|^0 = 1 (one empty payload) and |Π|^i = 0 for every i ≥ 1. The sum is 1 for every m ≥ 0. The only report is the marker alone (empty payload terminated by e). Capacity = 1 < 3.

So when the inherited alphabet has size 1, reserving it as an in-band marker does not yield three reports at any payload cap. A nonempty payload would require a payload symbol, which would be a new glyph, cost (b), or else a different construction (external frame, non-reserved structure), cost (c). Inside the reserved-marker class on a 1-glyph alphabet there is exactly one report.

When σ = 2, existing glyphs suffice once m ≥ 2 is permitted: capacity m + 1 ≥ 3, payload alphabet size 1, no third glyph. The marker is one of the two inherited symbols; the other is the unique payload glyph. At m = 2 the capacity is exactly 3.

### G3.3 No observable boundary and no observable length

The channel does not reveal length, position, or an endpoint. Two readings are covered, as named in the claim.

(i) Concatenation is idempotent on the single generator: the observation identifies a^k with a for every k ≥ 1.

(ii) The channel returns only the underlying set of glyphs that occur (support), not multiplicities, not order, and not length.

**Theorem G3.3.** Under either (i) or (ii), if |Σ| = 1 then there is exactly 1 distinguishable nonempty report. Capacity = 1 < 3. Three report values are therefore impossible on a unary alphabet in this channel. Reaching three reports requires a new glyph or a new observation convention. Repeating the unique glyph is neither: under (i) and under (ii) it does not produce a new observed object.

**Proof.** Let Σ = {a}.

(i) Every nonempty word is a^k for some k ≥ 1, and the channel sets a^k = a. The quotient of the nonempty words has one class. Capacity of nonempty reports is 1.

(ii) The support of a^k is {a} for every k ≥ 1. All nonempty words yield the same observation. Capacity is 1.

In both readings, 1 < 3. No choice of lengths, inside the reading, separates three objects. An external length, an in-band marker that is actually observed, a positional word whose positions are observed, or an observed pair would be a different channel: cost (c), a new observation convention. A new glyph is cost (b). At least one of those two exits is required. Theorem G3.3 does not say that a new glyph is sufficient under every unstated multiplication table; it says that without a new glyph and without a new observation convention the capacity stays 1.

Exact count on the support channel alone, which is reading (ii) and not reading (i). Nonempty supports of an alphabet of size q are the nonempty subsets, so the capacity is 2^q − 1.

- q = 1: 2^1 − 1 = 1 < 3, as above.
- q = 2: 2^2 − 1 = 3. Exactly three nonempty supports, {a}, {b}, and {a, b}, realised by the words a, b, and ab. A third glyph is not required. If the inherited alphabet already has size 2, existing glyphs suffice on this channel. If the inherited alphabet has size 1, one new glyph suffices and is necessary for this channel; that new glyph is a second glyph, not a third.
- q = 3: 2^3 − 1 = 7 ≥ 3, which is more alphabet than the support channel needs for three reports.

Reading (i) on two or more generators is not given a multiplication table here, so no capacity is claimed for it beyond the unary case. Distinct products are not assumed.

## Five-cycle

**Input, one sentence, not re-proved.** The conflict-graph theorem says that a faithful report on the five-cycle requires exactly three pairwise distinguishable report values.

**Consequence.** Let C(K, Σ) be the capacity of a class on an alphabet. The five-cycle can be reported faithfully inside that class if and only if C(K, Σ) ≥ 3, in which case any 3-element subset of the permitted reports is enough. It cannot be reported faithfully inside that class if C(K, Σ) ≤ 2. A construction with capacity strictly larger than 3 is admissible: the extra reports may go unused. "Exactly 3" is the number of report values the five-cycle requires, not a requirement that the ambient capacity equal 3.

A third glyph is required for the five-cycle if and only if one insists on staying inside a class whose capacity on the inherited alphabet is < 3, while enlarging the alphabet inside that same class is the permitted way to cross 3. It is not required by the number 3 alone.

On an inherited alphabet of size 2:

- G1, length 1: capacity 2 < 3, so a third glyph is required if the class stays length-1. Cost (b), together with the demand (a).
- G2, some permitted L ≥ 2: capacity 2^L ≥ 4 ≥ 3, so existing glyphs suffice. No cost (b).
- G3.2 reserved marker, σ = 2, m ≥ 2: capacity m + 1 ≥ 3, existing glyphs suffice.
- G3.2 fresh marker: pays (b) for e and then has capacity 2^{m+1} − 1, which is ≥ 3 once m ≥ 1. Sufficient, not necessary, if G2 at L ≥ 2 is available.
- Support channel (ii): capacity 2^2 − 1 = 3, existing glyphs suffice.

On an inherited alphabet of size 1:

- External framing, nonempty lengths ≤ N with N ≥ 3: capacity N ≥ 3. Existing glyph suffices. Cost (c) if the frame is new, cost (a) for three lengths, not (b).
- Reserved in-band marker: capacity 1 < 3 at every m. This class does not suffice. A payload glyph would be cost (b); an external frame would be cost (c).
- Collapse G3.3: capacity 1 < 3. A new glyph or a new observation convention is required. On the support channel, one new glyph (reaching q = 2) yields capacity exactly 3, so a third glyph is more than this channel needs.

## Answer list

Observation in every row: the decoder sees the whole constructed object named in that row, under the observation assumption above. A report value is not a glyph. A construction rule is not a glyph.

When three report values require a third glyph:

- They require a third glyph exactly when the inherited alphabet has size 2 and the permitted class has capacity < 3 on that alphabet, so the only in-class way to reach capacity ≥ 3 is to enlarge Σ. The length-1 class is the standard case: capacity = |Σ| = 2 < 3, hence |Σ| ≥ 3 is necessary, and the third element of Σ is cost (b). This necessity does not leave the length-1 class.
- They also fail, before any third glyph appears, when |Σ| = 1 and the class is reserved-marker or boundary-free collapse: capacities are 1 < 3. Collapse requires a new glyph or a new observation convention. Reserved-marker on σ = 1 stays at capacity 1 until the construction changes or a payload glyph is added. On the support channel, the new glyph that first yields 3 reports is a second glyph (capacity 2^2 − 1 = 3), not a third.
- They do not require a third glyph merely because three report values are required.

When existing glyphs suffice (capacity ≥ 3 with no new element of Σ):

- |Σ| = 2 and fixed L ≥ 2 permitted: capacity 2^L ≥ 4 ≥ 3.
- |Σ| = 2 and reserved marker with payload cap m ≥ 2: capacity m + 1 ≥ 3. At m = 2, capacity = 3.
- |Σ| = 2 and support observation: capacity 2^2 − 1 = 3.
- |Σ| = 1 and external length, nonempty words of length ≤ N with N ≥ 3: capacity N ≥ 3. At N = 3, capacity = 3. No second glyph and no third glyph.
- Pairing, as in the next list: capacity 2|A| ≥ 4 ≥ 3 when the inherited report set A satisfies |A| ≥ 2 and the tag set has size 2 and is drawn from existing symbols.
- Not sufficient: length-1 on |Σ| = 2 (capacity 2 < 3); unary collapse (capacity 1 < 3); reserved marker on σ = 1 (capacity 1 < 3); fresh marker at payload cap m = 0 (capacity 1 < 3); binary fixed length only if L = 1.

Which cost is paid for the five-cycle's 3 report values:

- Length-1 over a 2-glyph alphabet. Capacity = 2 < 3. Inside this class the shortfall is closed only by a third glyph. Pay (b), and pay (a) for the three values. Do not pay (c) if the class remains length-1. Inequality: |Σ| must satisfy |Σ| ≥ 3; inherited size 2 is strictly insufficient.
- Length-2 over a 2-glyph alphabet. Capacity = 2^2 = 4 ≥ 3. Existing glyphs suffice. Pay (c) if length 2 (or ordered pairing of two coordinates) was frozen out and is now allowed; do not pay (b). Pay (a) by using 3 of the 4 words. Inequality: 4 ≥ 3 and 2 < 3, so the length change is what crosses the threshold, not the alphabet.
- Unary with external length. Inherited |Σ| = 1. Capacity of nonempty lengths ≤ N is N, and N ≥ 3 gives N ≥ 3. Pay (c) for external framing or variable length if it was not already permitted. Pay (a) for three lengths (N = 3 has capacity exactly 3). Do not pay (b).
- Pairing (r, t) where r ranges over an inherited report set A and t ranges over a 2-element set T of existing symbols. The observed object is the ordered pair. Capacity = |A| · |T| = 2|A|, because projection is inverse to pairing and no further quotient is imposed. For an integer |A|, one has 2|A| ≥ 3 if and only if |A| ≥ 2: if |A| = 0 then capacity 0; if |A| = 1 then capacity 2 < 3; if |A| ≥ 2 then capacity ≥ 4 ≥ 3. When |A| ≥ 2, existing symbols suffice for the tag and the elements of A are report values, not new glyphs: pay (c) if ordered pairing is a new permission, pay (a) by selecting 3 pairs, do not pay (b). When |A| ≤ 1, this pairing does not yet provide three reports; a further glyph or a further construction is still required. If A is itself the length-1 binary alphabet, then A × T with |T| = 2 and T built from those symbols is the length-2 binary class, capacity 4, already counted in G2.

## What is proved, and what is not

Proved: the equalities and inequalities in G1, G2, G3.1, G3.2 (fresh and reserved, including the empty-payload count 1), and G3.3 for unary idempotence and for support observation at every finite alphabet size (capacity 2^{|Σ|} − 1 on nonempty supports). Proved from those counts: the five-cycle, needing exactly 3 report values by the cited input, forces a third glyph only inside classes whose inherited capacity is < 3, and does not force one in the sufficient classes listed above.

Not re-proved: the conflict-graph theorem. It is an input. One sentence was spent naming it.

Not claimed: a capacity for generator-idempotent concatenation on two or more generators. No multiplication table was given, and distinct products were not assumed.

Not claimed: that any named operator Z acts as the identity. Every capacity above is equality for the object set of that class as defined.
