import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.LagrangianBlocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ResidualForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Flags
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Basic
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.LagrangianSigns
open Charts Function Module R.Setting
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {κ A : Type} [Field κ] [CommRing A] [Algebra κ A]
  {w : Lifts D κ} {B : D.Layer} {Q Q' Q₀ : Finset D.Probe}

variable (X B Q) in
abbrev Suf : Prop := B.Sufficient (⊥ : D.Pt X) Q

def Above (Q₀ Q : Finset D.Probe) : Prop := Q₀ ⊆ Q ∧ (⊤ : D.Layer).Splits Q

theorem Above.suf (h : Above Q₀ Q) (a : B.IsAnticyclotomic₂) (s : Suf X B Q₀) : Suf X B Q :=
  s.mono h.1 ⟨h.2.1, fun q _ => q.split_of_isAnticyclotomic a⟩ fun q _ => simple_bot q

variable (A B) in
def br (b : Bool) : B.Gal →* A := (Int.castRingHom A).toMonoidHom.comp ((Units.coeHom ℤ).comp (cond b B.ωGal 1))

@[simp] theorem branchCharacter_false (g) : br A B false g = 1 := Int.cast_one
@[simp] theorem branchCharacter_true (g) : br A B true g = (B.ωGal g : ℤ) := rfl

variable (w) in
abbrev branch (b t : Bool) : Fam D.Probe κ := fun Q => blk (space (w ⊤ Q t)) (br κ ⊤ b)

variable (X w B) in
structure Fine : Prop where
  anti : B.IsAnticyclotomic₂
  solves : ∀ {Q}, Suf X B Q → ∃ F lam, Solves B Q F lam w
  ne : ∀ {Q Q'}, Suf X B Q → Suf X B Q' → Q ⊆ Q' → ∀ t, ∃ x : Q' → κ, (∀ q, q.1 ∉ Q → x q = 0) ∧ phi (w B Q' t) (x ∘ Prod.fst) ≠ 0

namespace Fine
variable (h : Fine X w B) (s : Suf X B Q) (t : Bool)
include h s

theorem vec : IsVec (w B Q t) := let ⟨_, _, k⟩ := h.solves s; let ⟨_, _, n⟩ := h.ne s s subset_rfl t; isVec_of_phi (k.pluck t) n

theorem iso : ∀ v ∈ space (w B Q t), ∀ v' ∈ space (w B Q t), form (Prod.map id (·⁻¹)) v v' = 0 := by
  obtain ⟨_, _, k⟩ := h.solves s
  simpa only [← h.anti.cGal_eq] using k.iso t

theorem stable (g v) (hv : v ∈ space (w B Q t)) : tr g v ∈ space (w B Q t) := by
  obtain ⟨_, _, k⟩ := h.solves s
  have e : ∀ a, w B Q t (two (galMulPlaces g) ∘ a) = ((galPerm B Q g).sign : ℤ) * w B Q t a := fun a => by
    rw [← (h.vec s t).perm, ← k.inv t g (a ∘ galPerm B Q g)]
    congr 2; ext1 ⟨q, x⟩; simp [galPerm]
  have := ((h.vec s t).isVec_and_space_monomialTensorAction (π := two (galMulPlaces g)) ((galPerm B Q g).sumCongr (galPerm B Q g)).surjective fun _ => isUnit_one).2.ge ⟨v, hv, rfl⟩
  rw [← SignedPerm.space_unit_mul (isUnit_sign (galPerm B Q g).sign).unit]
  unfold monomialTensorAction mono at this
  simp only [e, Finset.prod_const_one, one_mul] at this
  exact this

theorem bas' {x} (n : phi (w B Q t) (x ∘ Prod.fst) ≠ 0) : ∃ v, Bas (space (w B Q t)) x v := by
  choose v m e using fun j => sl_surj (h.vec s t) n fun z => if z.2 = 1 then if z.1 = j then 1 else 0 else 0
  exact ⟨v, h.stable s t, sl_inj (h.vec s t) (sl_surj (h.vec s t) n), m, fun j q g => congrFun (e j) (q, g)⟩

theorem bas : ∃ x v, Bas (space (w B Q t)) x v := (h.ne s s subset_rfl t).imp fun _ n => h.bas' s t n.2

theorem drops (η : B.Gal →* A) (s' : Suf X B Q') (le : Q ⊆ Q') : Drops le (blk (space (w B Q t)) η) (blk (space (w B Q' t)) η) := by
  obtain ⟨x, z, n⟩ := h.ne s s' le t
  obtain ⟨v, b⟩ := h.bas' s' t n
  obtain ⟨_, _, k⟩ := h.solves s'
  have d := k.drop t Q le (h.vec s t).ne (by
    obtain ⟨J, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨I, -, rfl⟩ := (Finset.subset_image_iff (f := placesInclusion le) (s := .univ) (t := J)).1 fun a m => Finset.mem_image.2
      ⟨(⟨a.1, of_not_not fun k => right_ne_zero_of_mul n (Finset.prod_eq_zero m (z _ k))⟩, a.2), Finset.mem_univ _, rfl⟩
    exact ⟨I, left_ne_zero_of_mul n⟩)
  refine b.drops η le ⟨h.stable s t, sl_inj (h.vec s t) fun y => ?_, fun j => d _ (b.mem _) fun a m => ?_,
    fun j q g => (b.val (inc le j) (inc le q) g).trans (by simp)⟩ z
  · obtain ⟨u, m, e⟩ := sl_surj (h.vec s' t) n fun a => if m : a.1.1 ∈ Q then y (⟨_, m⟩, a.2) else 0
    exact ⟨_, d u m fun a m => by simpa [m, z] using congrFun e a, funext fun a => (congrFun e (placesInclusion le a)).trans (dif_pos a.1.2)⟩
  · simpa [z _ m, show a.1 ≠ inc le j from fun e => m (e ▸ j.2)] using b.val (inc le j) a.1 a.2

theorem sys (η : B.Gal →* A) (π : A →+* κ) (loc : ∀ x, π x ≠ 0 → IsUnit x) : Sys (Above Q) fun Q => blk (space (w B Q t)) η where
  chart g := by
    obtain ⟨x, v, b⟩ := h.bas (g.suf h.anti s) t
    simp only [b.blk_eq η, exists_chart_iff]
    exact (b.exists_ne η π).imp fun _ => loc _
  iso g := let ⟨_, _, b⟩ := h.bas (g.suf h.anti s) t; b.iso η (h.iso (g.suf h.anti s) t)
  drops g g' := h.drops (g.suf h.anti s) t η (g'.suf h.anti s)

theorem red (top : Fine X w ⊤) {η : B.Gal →* A} (π : A →ₐ[κ] κ) {b} (e : ∀ g, π (η g) = br κ B b g) {u} :
    u ∈ branch w b t Q ↔ ∃ a ∈ blk (space (w B Q t)) η, π ∘ a = u := by
  obtain ⟨_, _, a⟩ := h.bas s t
  obtain ⟨_, _, c⟩ := top.bas (s.of_le le_top) t
  obtain ⟨_, _, k⟩ := h.solves s
  rw [← a.red π e, ← Submodule.mem_comap, ← a.eig]
  refine SetLike.ext_iff.1 (Submodule.eq_of_le_of_finrank_eq (fun u m => a.eig.ge ?_) (c.finrank.trans a.finrank.symm)) u
  rw [Submodule.mem_comap]
  convert k.pull t ⊤ le_top (h.vec s t).ne _ (c.eig.le m) using 1
  ext (k | k) <;> cases b <;> simp

end Fine

theorem Fine.rank (h : Fine X w ⊤) (h2 : (2 : κ) ≠ 0) (s : Suf X ⊤ Q) :
    ∑ b, finrank κ ↥(branch w b true Q ⊓ branch w b false Q) + finrank κ (flag (w ⊤ Q) true) = Fintype.card (Layer.Places ⊤ Q) + 2 * Q.card := by
  choose x v k using h.bas s
  have sp := fun W => finrank_split (ι := Q) (W := W) h2 (br κ (⊤ : D.Layer)) (σ := Layer.toGal ⊤ D.σK)
    (fun e => by simpa using congrArg (Layer.ωGal ⊤) e) branchCharacter_false ((Layer.toGal_surjective ⊤).forall.2 fun g n => by
      have : D.ω g ≠ 1 := fun e => n ((Layer.toGal_eq_one ⊤).2 (D.mem_Kω.2 ⟨g.2, e⟩))
      simp [Int.units_ne_iff_eq_neg.1 this])
  have e : ∀ b, finrank κ ↥(branch w b true Q ⊓ branch w b false Q) = finrank κ ((flag (w ⊤ Q) false).comap (emb (br κ ⊤ b))) := fun b => by
    rw [branch, branch, (k _).eig, (k _).eig]; rfl
  have := sp _ (h.stable s true)
  rw [Fintype.sum_bool, ← (k _).eig, ← (k _).eig, (k _).finrank, (k _).finrank, (h.vec s _).finrank_space, Fintype.card_coe] at this
  rw [Fintype.sum_congr _ _ e, sp (flag _ false) fun g u m => ⟨h.stable s _ g u m.1, h.stable s _ g u m.2⟩, add_comm, finrank_flag (h.vec s), two_mul, this]

end ArtinSoluble.L.LagrangianBundles.LagrangianSigns
