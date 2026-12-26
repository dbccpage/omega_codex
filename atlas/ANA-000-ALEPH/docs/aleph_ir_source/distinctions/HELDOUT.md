# HELDOUT — pre-registered predictions (MUSE-IR-004 CP3)

Written BEFORE running any marked/suffix computation in this checkpoint
(no Python enumeration had been run at time of writing; predictions below
are hand-derived combinatorics). AuthorityEffect: None.

## Held-out configuration

- Alphabet A = {7, 8, 9, 10}, inputs = all words of length 0..3 over A
  (1 + 4 + 16 + 64 = 85 words).
- Probe sets P: every subset of A (16 subsets), grouped by |P|.
- Reports compared as actual partitions (fibres) of the 85 inputs:
  marked partition vs singleton profile (K(x), K(x++[p]) for p in P)
  vs explicit suffix profile over all z in P* with |z| <= 3.
  Singleton/suffix K presented three ways: position relation,
  first-occurrence labels, last-occurrence labels.

## Predictions

P1. Fibre equality: for every P, marked fibres = singleton fibres
    = suffix(<=3) fibres, under all three K presentations.

P2. Class counts (number of fibres) by |P|, same for every P of that size:
    - |P| = 0 (1 subset): 9 classes.
      (K classes by length 0..3: 1 + 1 + 2 + 5.)
    - |P| = 1 (4 subsets): 23 classes.
      (By length: 1 + 2 + 5 + 15; length 3: partitions of 3 positions
      with b blocks contribute b+1 markings: 1*2 + 3*3 + 1*4 = 15.)
    - |P| = 2 (6 subsets): 51 classes.
      (By length: 1 + 3 + 10 + 37; a partition with b blocks admits
      sum_k C(b,k) * P(2,k) markings: b=1:3, b=2:7, b=3:13.)
    - |P| = 3 (4 subsets): 85 classes, 0 merged pairs (injective:
      exactly one unprobed literal in a known alphabet).
    - |P| = 4 (1 subset): 85 classes, 0 merged pairs.

P3. Merged unordered pairs (sum over fibres of C(size,2)):
    - |P| = 1: 153 per subset.
      (Length 1: 3; length 2: 24; length 3: 126, hand-enumerated by
      number of probed positions and unprobed pattern.)
    - |P| = 3 and |P| = 4: 0.
    - |P| = 2: strictly between 0 and 153 (not injective, finer than
      |P| = 1); exact value not pre-registered.
    - |P| = 0: strictly greater than 153; exact value not pre-registered.

P4. Non-injectivity witness for |P| <= 2: two distinct unprobed literals
    c != d give marked([c]) = marked([d]) with [c] != [d]; no such pair
    exists for |P| >= 3 within this alphabet.

P5. Append determination: appending p in P to a marked report is always
    determined by the report alone; appending an unprobed letter is
    determined by the report alone iff the report has no unlabelled
    class (checked on all 85 inputs x all letters, against the actual
    marked report of the appended word: where the partial operation is
    defined it agrees; where undefined, two inputs sharing the report
    give different appended marked reports — or, if no such pair exists
    in this finite set, that absence is reported as a finite-set artifact,
    not as determination).
