# Separation of the three costs

Costs, counted separately:

- **(a)** number of distinguishable report values the consumer must receive.
- **(b)** alphabet size \(|\Sigma|\) (glyphs).
- **(c)** the permitted construction class: which strings (or presentations) over \(\Sigma\) are allowed as reports. Capacity of a class is the number of distinct decoder observations it can produce.

The five-cycle is used only as a consumer of the statement: **3 distinguishable values are necessary and sufficient as report values**. That is always a demand \((a)=3\). It is not, by itself, a demand on \((b)\) or \((c)\).

A construction class \(C\) has capacity \(|C|\) when the decoder's observation map is injective on \(C\). If that map collapses several strings to one observation, capacity is the number of distinct images, not the number of strings written.

---

## 1. (a) moves; (b) and (c) stay fixed -- and the contrasting case where (a)=3 forces (b)

**Logic.** Needing 3 values is always an (a)-demand of 3. It forces (b) to increase only when every allowed construction over the current \(\Sigma\) has capacity strictly less than 3.

**Case A -- (a) from 2 to 3; (b) and (c) fixed.**  
Construction is frozen at length-1 words. The alphabet is already \(|\Sigma|=3\), so the third report value is an existing third glyph. No new glyph, no new operation, no change of length.

Capacity: the length-1 class is \(\Sigma\) itself. If the decoder reads the single glyph, there are exactly \(|\Sigma|=3\) observations. Previously only 2 of them were used as report values; using the third glyph raises (a) from 2 to 3. (b) stays 3. (c) stays "length 1".

**Case B -- same freeze, smaller alphabet: (a)=3 forces (b) +1.**  
Construction still frozen at length 1, but \(|\Sigma|=2\). Capacity of the only allowed class is 2, which is less than 3. There is no unused glyph and no longer word to spend. Supplying a third distinguishable length-1 value requires a third glyph: (b) goes from 2 to 3. (c) does not change.

So the same (a)-demand of 3 leaves (b) fixed in Case A and raises (b) by 1 in Case B. The difference is only whether current capacity is already at least 3.

---

## 2. (c) increases; (b) does not

\(|\Sigma|=2\), previously only length 1 permitted. Capacity was 2 (the two glyphs). The consumer needs 3 values.

Permit length-2 words. New construction class: all words of length 2 over a binary alphabet. There are \(2^2=4\) of them. Choose three: \(00\), \(01\), \(10\). No third glyph.

Capacity proof: two distinct length-2 strings differ in at least one coordinate. A decoder that reads both coordinates separates all 4 strings, hence separates the chosen 3. (b) stays 2. (c) changes because length 2 was not previously permitted. (a) is met at 3, with one unused word (\(11\)) left in the class.

---

## 3. (b) increases; (c) does not

\(|\Sigma|=2\), construction class fixed as length-1 words only. Capacity is 2. Add one glyph. New alphabet size 3. Still only length-1 words.

Capacity proof: the class is exactly the set of single glyphs. After the addition it has 3 elements, and reading the glyph separates them. (b) goes from 2 to 3. (c) is unchanged: the permitted shape is still "one glyph, no longer word, no pairing". (a) is met at 3.

This is the dual of section 2: the same shortfall (capacity 2, need 3) can be paid entirely in (b) or entirely in (c).

---

## 4. Neither (b) nor (c) increases: an existing side channel

The old report \(r\) is already delivered by a channel that exists before the new demand. The new demand is a tag with 2 distinguishable values. Length-1 tags are already a permitted presentation, and \(|\Sigma|\ge 2\) already, so two tag glyphs are already in the alphabet.

Then (a) for the tag is 2, met by two existing length-1 glyphs. (b) does not grow. (c) does not grow: no new length, and no new operation. The pair \((r,\mathrm{tag})\) is two already-permitted presentations on two already-existing channels, not a new string built by a new rule.

**Boundary.** Opening a new pairing operation would be an increase in (c) if pairing was not already a permitted way to present \((r,\mathrm{tag})\). Reusing a channel and a glyph that were already allowed is not that increase. Inventing a product construction that was not in the class is.

---

## 5. False economy: one glyph, repeated, with no visible boundary

Using one glyph three times without a boundary the decoder can see does **not** yield three values.

Smallest formalization: let the observation map send every nonempty string on a singleton alphabet to one point,
\[
a \mapsto \ast,\qquad aa \mapsto \ast,\qquad aaa \mapsto \ast.
\]
The image has size 1. Capacity of \(\{a,aa,aaa\}\) under this map is 1, not 3.

Why the map is forced when no boundary is visible: the decoder's observation is "this glyph occurred", with no counted run length and no separator. All three writings produce that same observation, so they are one report value. Repetition is not a new glyph and, absent a readable length or cut, not a new construction the decoder can use. Paying (a)=3 still requires either a larger distinguishable alphabet, a class whose distinct members the decoder actually separates, or an existing channel that already separates them (sections 1-4).

---

The chromatic number is a lower bound on cost (a) only; it is not a lower bound on (b) or (c) until the construction class is fixed.
