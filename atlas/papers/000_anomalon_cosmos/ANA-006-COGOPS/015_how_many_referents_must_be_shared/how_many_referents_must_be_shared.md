# How many referents must two actors establish?

Two actors share the sizes of their vocabularies and agree that every local label has one distinct counterpart. They do not yet share a dictionary. Teaching every word separately can cost much more than teaching the distinctions needed by a family of questions. For a finite vocabulary the exact number of trusted examples is the vocabulary size minus the size of its largest indistinguishable class of labels.

## A dictionary task

Let the sender's and receiver's vocabularies each have n ≥ 1 elements. The unknown dictionary π is an arbitrary bijection between them. The sender declares a finite family of subsets of its labels. For each subset, the receiver must identify the *set* of its translated labels. In particular it must be able to answer for every receiver label whether it belongs. The parties know the family in sender coordinates. A unit-cost anchor identifies the receiver counterpart of one named sender label without error. Only the receiver selects the query, from public information and past replies. A teacher's choice of which example to volunteer cannot encode extra information. Guesses must be right for every bijection.

Give each sender label its membership vector across the declared sets. Labels with the same vector form a class. Let M be the size of the largest class. Query every label outside a class of size M. This uses n − M anchors. Each known translated label inherits its known vector, and every unassigned receiver label must have the vector of the omitted class. Thus all demanded sets are recovered even if the dictionary within that class remains undetermined.

Conversely consider a completed transcript. If two unqueried sender labels have different vectors, exchange their two images in a dictionary compatible with the transcript. All observed anchors and all adaptive query choices are preserved. At least one required translated set changes. On any successful branch all unqueried labels must therefore lie in a single class, which forces at least n − M queries. This also covers an empty family, in which every label has the same vector.

## What changes when a question is added?

Use labels A through F. A first editor asks for translations of {A,B,C} and {A,B,C,D}. The classes have sizes three, one and two. Anchoring D, E and F suffices and three is minimal. A later editor adds {A,D,E}. The old three-label class splits into {A} and {B,C}, while E separates from F. Now the largest class has size two and four anchors are necessary. The first editor's particular anchors can be extended by querying A. If instead the receiver must reconstruct the entire dictionary, it needs five anchors. All three prices concern the same actors and the same six words.

## Paying for lost anchor replies

Now schedule all queries before any answers arrive. Allow repeated requests about the same label. Up to f replies may be visibly erased at arbitrary positions. The dictionary remains fixed and every surviving reply is correct. For a family with at least two classes, put k = f + 1. The exact fixed-panel price is the smaller of

- k(n − M), and
- M floor(k/2) + (n − M) ceil(k/2).

Indeed, let wᵢ be the number of requests for label i. Two labels i,j of different classes can both be left completely unanswered exactly when the eraser can pay wᵢ + wⱼ. The noiseless transcript argument therefore requires and suffices that this sum be at least k for every such pair. Choose a label of least weight m. If m ≤ floor(k/2), every label outside its class must carry at least k − m requests. Its class has at most M labels. The panel costs at least Mm + (n − M)(k − m). As a function of m this is linear, so the smaller endpoint at m = 0 or floor(k/2) is a lower bound. If the minimum weight exceeds floor(k/2), every label already carries at least ceil(k/2), giving the same bound. For attainment, put the minimizing m on each label in a largest class and k − m on all others. Every cross-class pair meets the required sum. A single-class family always costs zero.

In the revised six-word example M = 2. Four anchors suffice with reliable delivery. One permitted erasure raises the price to six, attainable by asking every word once. Repeating each of the four original requests would cost eight. With two erasures the price is ten: query the two labels of one largest class once each and the other four twice each. Redundancy can therefore change which words it is economical to teach. This result concerns erasures reported to the receiver. An unflagged wrong counterpart presents a different decoding problem.

This extends the orientation example in the institutional transfer study, which showed how an aligned frame could restore a lost distinction. The unknown object here is an entire permutation and the price concerns only the named semantic tasks. Real vocabularies can have synonyms, context dependence or missing correspondences. The step assigning all remaining meanings to one class uses bijectivity directly. Mathematically the argument uses the permutations fixing the observed anchors. Group bases study the stronger task of eliminating every residual symmetry. The finite check groups all 720 dictionaries by observed answers and tests which anchor sets determine the translated categories. [Transfer study](../../../../../experiments/008_institutional_knowledge_transfer/research_report.md) · [Burness on permutation bases](https://arxiv.org/abs/2006.10510) · [Finite checks](../../../../code/rust/cognitive_warfare/tests/actor_records.rs)
