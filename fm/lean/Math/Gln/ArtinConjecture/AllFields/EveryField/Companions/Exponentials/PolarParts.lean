import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.PositionSections.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix
namespace ArtinAllFields.EF.Companions₂.RigidExponentials
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen Filter Topology LocalAtP
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν α Γ : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S] [Fintype ν] [DecidableEq ν] [Fintype α]
variable {r : K.fixingSubgroup → Matrix ν ν R} {ρ : ContinuousWeilRep K R ν} {z z' : K.fixingSubgroup → ν → R}

theorem rel_cls {c : α → _} (h : ∀ b, c b ∈ Z1 ρ) {a : α → R} : ∑ b, a b • cls ρ (c b) = 0 ↔ ∃ y, cob ρ y = ∑ b, a b • c b := by
  have := cls_eq_zero (∑ b, a b • ⟨c b, h b⟩ : Z1 ρ).2
  rw [cls_eq (Subtype.prop _), Subtype.coe_eta] at this
  simpa only [map_sum, map_smul, ← cls_eq, Submodule.coe_sum, Submodule.coe_smul] using this

theorem cob_per [DecidableEq α] {τ : ContinuousWeilRep K R α} {X} (h : IsPeriod X τ ρ) (y s) : cob ρ (X *ᵥ y) s = X *ᵥ cob τ y s := by
  rw [cob_apply, cob_apply, Matrix.mulVec_sub]; exact congrArg (· - _) (h.mor.comm s y).symm

theorem per_tw {X β} (h : IsPeriod X (ofChar β) ρ) (η) : IsPeriod X (ofChar (β * η)) (twist ρ η) := by
  rw [← Kinds.twist_ofChar]; exact Kinds.period_twist h η

def one (f : Γ → R) (g : Γ) : Matrix Unit Unit R := .of fun _ _ => f g
@[simp] theorem one_vec (f : Γ → R) (g v i) : (one f g *ᵥ v) i = f g * v () := by simp [one, Matrix.mulVec]

variable (r ρ) in
def Link : Prop := Continuous r ∧ ∀ s, r (weilToGalois s) = ρ s

namespace Link
theorem char {f : K.fixingSubgroup → R} {δ : Kˣ →ₜ* Rˣ} (c : Continuous f) (e : ∀ s, f (weilToGalois s) = δ (recip s)) : Link (one f) (ofChar δ) :=
  ⟨continuous_matrix fun _ _ => c, fun s => Matrix.ext fun _ _ => e s⟩

variable (h : Link r ρ)
include h
theorem mul (a b) : r (a * b) = r a * r b :=
  denseRange_weilToGalois.induction_on₂ (p := fun a b => r (a * b) = r a * r b) (isClosed_eq (h.1.comp continuous_mul) (h.1.fst'.mul h.1.snd'))
    (fun a b => by rw [← map_mul, h.2, h.2, h.2, map_mul]) a b

def hom : K.fixingSubgroup →ₜ* Matrix ν ν R := ⟨⟨⟨r, by simpa using h.2 1⟩, h.mul⟩, h.1⟩

theorem mem (m : z ∈ cocycles r) : (fun w i => algebraMap R (Per p R) (z (weilToGalois w) i)) ∈ Z1 ρ := gal_mem (r := h.hom) h.2 m
theorem surj (x) : ∃ z ∈ cocycles r, ofGal ρ z = x := exists_ofGal (r := h.hom) h.2 x

theorem cob (v : ν → R) (s i) : cob ρ (fun i => algebraMap R (Per p R) (v i)) s i = algebraMap R _ ((r (weilToGalois s) *ᵥ v - v) i) := by
  simp only [cob_apply, Pi.sub_apply, tw_apply, smul_algebraMap]; simp [h.2, Matrix.mulVec, dotProduct, Algebra.smul_def]

theorem const (m : z ∈ cocycles r) {x} (e : ∀ w i, Blk.cob ρ x w i = algebraMap R _ (z (weilToGalois w) i)) :
    ∃ v, (∀ i, x i = algebraMap R _ (v i)) ∧ ∀ g, z g = r g *ᵥ v - v := (exists_const (r := h.hom) h.2 m e).imp fun v k =>
  ⟨k, congrFun <| denseRange_weilToGalois.equalizer m.1 ((h.1.matrix_mulVec (continuous_const (y := v))).sub (continuous_const (y := v))) <| funext₂ fun s i =>
    Per.isClosedEmbedding_algebraMap.injective ((e s i).symm.trans (funext k ▸ h.cob v s i))⟩

theorem rel {z : α → _} (m : ∀ b, z b ∈ cocycles r) {a : α → R} {v} (e : ∀ g, ∑ b, a b • z b g = r g *ᵥ v - v) : ∑ b, a b • ofGal ρ (z b) = 0 :=
  (rel_cls fun b => h.mem (m b)).2 ⟨_, funext₂ fun s i => (h.cob v s i).trans (by rw [← e]; simp [Algebra.smul_def])⟩

theorem eq_iff (m : z' ∈ cocycles r) : z ∈ cocycles r ∧ ofGal ρ z = ofGal ρ z' ↔ ∃ v, ∀ g, z g = z' g + (r g - 1) *ᵥ v := by
  obtain ⟨z, rfl⟩ := add_left_surjective z' z
  have (k : z ∈ cocycles r) : ofGal ρ (z' + z) = ofGal ρ z' ↔ ∃ v, ∀ g, z g = r g *ᵥ v - v := by
    rw [ofGal_add (r := h.hom) h.2 m k, add_eq_left]; exact ofGal_eq_zero (r := h.hom) h.2 k
  simp only [add_mem_cancel_left m, and_congr_right this, Pi.add_apply, add_right_inj, Matrix.sub_mulVec, Matrix.one_mulVec]
  refine and_iff_right_of_imp fun ⟨v, e⟩ => ?_
  rw [funext e]
  exact ⟨(h.1.matrix_mulVec continuous_const).sub continuous_const, fun a b => by simp [h.mul, Matrix.mulVec_sub]⟩

theorem base {f : R →+* S} {ρ'} (k : Over f ρ ρ') : Link (fun g => (r g).map f) ρ' :=
  ⟨h.1.matrix_map k.hom.cont, fun s => Matrix.ext fun i j => by simp [h.2, k.eq]⟩

theorem map {f : R →+* S} {r' ρ'} (h' : Link r' ρ') (k : Over f ρ ρ') (m : z ∈ cocycles r) :
    (fun g i => f (z g i)) ∈ cocycles r' ∧ ofGal ρ' (fun g i => f (z g i)) = k.map (ofGal ρ z) := by
  obtain rfl := denseRange_weilToGalois.equalizer h'.1 (h.base k).1 (funext fun s => (h'.2 s).trans ((h.base k).2 s).symm)
  exact ⟨⟨continuous_pi fun i => k.hom.cont.comp ((continuous_apply i).comp m.1), fun a b => by ext; simp [m.2, Matrix.mulVec, dotProduct]⟩,
    (map_ofGal (r := h.hom) h.2 k m).symm⟩
end Link

variable (F : Frame K) (hp : p ≠ 2)
include hp
theorem unit_val (σ) (k : Emb p K → ℕ) : IsUnit (val F σ (∏ τ ∈ {σ}ᶜ, F.ell R τ ^ k τ)) := by
  rw [val_prod F hp]; exact .map _ (Ne.isUnit (by rw [Ne, per_prod F hp]; simp))

theorem pole {δ : Kˣ →ₜ* Rˣ} {σ} {k : Emb p K → ℕ} {n d : ℕ} (w : wt δ σ = n) (e : k σ = n + d) : ∃ u, ∃ c ∈ Z1 (ofChar δ), F.exp δ σ = cls _ c ∧
    (∀ s, dd (δ / xz R (k ·)) s (F.ell R σ ^ d * u) = lk R F k * c s ()) ∧ (∀ τ ≠ σ, F.ell R τ ^ k τ ∣ u) ∧ IsUnit (val F σ u) := by
  obtain ⟨s, c, P, v, ex⟩ := exp_spec F hp w
  refine ⟨(∏ τ ∈ {σ}ᶜ, F.ell R τ ^ k τ) * s, c, polar_mem F hp P, ex, fun g => ?_,
    fun τ ne => (Finset.dvd_prod_of_mem (fun τ => F.ell R τ ^ k τ) (by simpa)).mul_right _, by rw [map_mul, v, mul_one]; exact unit_val F hp σ k⟩
  have : xz R (k ·) = emb R σ ^ d * ((∏ τ ∈ {σ}ᶜ, emb R τ ^ (k τ : ℤ)) * emb R σ ^ n) := by
    rw [xz, Fintype.prod_eq_mul_prod_compl σ, zpow_natCast, e, pow_add, mul_rotate, mul_assoc]
  rw [((eig_ell R F σ hp).pow d).characterCoboundary_eigen_mul, (eig_prod R F k hp _).characterCoboundary_eigen_mul,
    (polar_iff F (σ := σ) (n := n) (c := c)).1 (by rwa [mul_assoc, mul_assoc, ← this, div_mul_cancel]), lk, Fintype.prod_eq_mul_prod_compl σ, e]
  ring

end ArtinAllFields.EF.Companions₂.RigidExponentials
