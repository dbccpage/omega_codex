import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«0.8.6.0.0.ProposalFidelityCore»
import Aleph.«0.8.6.1.1.ChannelsFrontier»

/-!
# PFP 010 — NonabelianHolonomy
Source: `ANA-050-PFP/010_pfp_holonomy_checks_and_model_pilots/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 5876ea5b330212a458736e996e0d3661c5645fe3
AuthorityEffect: None. See PFPCompressionReview.md for the Lean 4.33.0 build audit.

PFP10-05–06,12,15: preserve nonabelian product and gauge conjugation; do not replace by additive holonomy. PFP10-13 all-identity skip is only a sound optimization, not a complete flatness test.

Retained obligations / evidence (not implied by the Lean fragment):
PFP10-01–04 group-table and lattice well-formedness, PFP10-07 open-lattice and torus classification (path-independence construction), PFP10-08–14,16–47 exact tables, seam exhaustive counts, pilot leakage and checker mutation receipts remain in original files. The general group laws above are assumed; original LatticeDecimation Lean and full axiom report stay retained.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.plaquette_d1_d0
#check Aleph.Discovery.Pfp.clean_scan_without_coverage
#check Aleph.Discovery.Pfp.refuse_all_sound_but_useless
#check Aleph.Discovery.Pfp.no_accepted_invalid

namespace PFPReview.F010

/-- Paper 010 §2: an abstract group with precisely the supplied laws.
No assumption of commutativity. Products of four *oriented* edges are
used; a reversed edge is assigned the inverse by the lattice checker. -/
structure Laws (G : Type) where
  mul : G → G → G
  inv : G → G
  one : G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mulOne : ∀ a, mul a one = a
  oneMul : ∀ a, mul one a = a
  mulInv : ∀ a, mul a (inv a) = one
  invMul : ∀ a, mul (inv a) a = one
  invOne : inv one = one

def product {G : Type} (g : Laws G) (a b c d : G) : G :=
  g.mul (g.mul (g.mul a b) c) d

theorem all_identity_skip {G : Type} (g : Laws G) :
    product g g.one g.one g.one g.one = g.one := by
  simp [product,g.oneMul]

/-- Gauge transform oriented edge u→v by h(u)^-1 x h(v). -/
def gauge {G : Type} (g : Laws G) (u x v : G) : G :=
  g.mul (g.mul (g.inv u) x) v

theorem gauge_comp {G : Type} (g : Laws G) (u v w x y : G) :
    g.mul (gauge g u x v) (gauge g v y w) = gauge g u (g.mul x y) w := by
  unfold gauge
  simp only [g.assoc]
  rw [← g.assoc v (g.inv v) (g.mul y w), g.mulInv, g.oneMul]

theorem gauge_plaquette {G : Type} (g : Laws G)
    (u v w z a b c d : G) :
    product g (gauge g u a v) (gauge g v b w)
      (gauge g w c z) (gauge g z d u) = gauge g u (product g a b c d) u := by
  unfold product
  rw [gauge_comp,gauge_comp,gauge_comp]

theorem gauge_flat {G : Type} (g : Laws G) (u : G) :
    gauge g u g.one u = g.one := by simp [gauge,g.mulOne,g.invMul]

/-- The seam commutator for a torus is the identity iff seams commute. -/
theorem seam_commutes_iff {G : Type} (g : Laws G) (a b : G) :
    product g b a (g.inv b) (g.inv a) = g.one ↔ g.mul b a = g.mul a b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => g.mul x (g.mul a b)) h
    simp only [product, g.assoc, g.oneMul] at h1
    rw [← g.assoc (g.inv a) a b, g.invMul, g.oneMul,
      g.invMul, g.mulOne] at h1
    exact h1
  · intro h
    unfold product
    rw [h, g.assoc a b (g.inv b), g.mulInv, g.mulOne, g.mulInv]

end PFPReview.F010
