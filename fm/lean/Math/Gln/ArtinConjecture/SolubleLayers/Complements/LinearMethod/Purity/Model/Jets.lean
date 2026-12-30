import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.BaseChangeCharacters
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Limits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.JetExistence
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Purity₂.Mod
open Fam LimitFormBaseChange
open Multivectors (Jet)
open Blk (gal recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {K L : LimitField p} [B.Over K.toSubgroup] {π π₁ : ℕ → Z.Form}
  {S : Set (Place p)} {O : Coef p} {f : ℕ} (h : IsLim B W K π S O) (r : Reach K.toSubgroup L.toSubgroup) (u : IsUp π L.toSubgroup π₁)
  (gen : Generic B W K π f) (k : Keeps (cen B K π) f L.toSubgroup)
include h r u gen k

theorem rootsUp {v} (hv : Place.ofSeq p v ∈ pPlaces p) : ∀ᶠ m in NatHyperfilter, Multivectors.Par.RootsUp B (π m) (π₁ m) (v m) (v m) f := by
  filter_upwards [u.rootsPow h r gen k hv, h.field.resDeg v, u.field.resDeg v, u.bc, h.basic] with m rt a b bc ba
  obtain ⟨s, e⟩ := Z.exists_ofRoots (ba.coeff_zero (v m))
  have e₁ := rt _ (.id _) s (by rwa [Polynomial.map_id])
  refine ⟨_, ?_, (Nat.mul_div_cancel' (Z.resDeg_dvd bc.le _)).symm, fun z => ?_⟩
  · rw [a, b]; exact Lim.deg_dvd k r.le hv
  have ev (s : Multiset ℂ_[p]) (z) : (Z.ofRoots s).eval z = 0 ↔ ∃ a ∈ s, 1 = a * z := by simp [Z.ofRoots, Polynomial.eval_multiset_prod, sub_eq_zero]
  rw [Polynomial.map_id] at e₁
  rw [e, e₁, ev, ev]
  exact fun ⟨a, m, e⟩ => ⟨_, Multiset.mem_map_of_mem _ m, by rw [← mul_pow, ← e, one_pow]⟩

variable [B.Over L.toSubgroup] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C]

theorem exists_jet_up {J : Jet h.forms ℂ_[p] C} (one : J.IsOne) {c : Cocycle W.N B K C} (hc : c.IsBlk 1 (Multivectors.base W 1 J.chars)) :
    ∃ J₁ : Jet (u.isLim h r).forms ℂ_[p] C, J₁.IsOne ∧ c.IsBlk 1 (Multivectors.base W 1 J₁.chars) := by
  obtain ⟨J₁, one₁⟩ := Multivectors.exists_jet C (u.isLim h r) (u.generic h r gen k)
  have hL : ∀ g ∈ L.toSubgroup, 1 * g * 1⁻¹ ∈ K.toSubgroup := fun g m => by simpa using r.le m
  have ex (w : B.PrimesAboveP L) : ∃ (v : B.PrimesAboveP K) (s : _), Multivectors.Link 1 v w s := ⟨_, Multivectors.exists_link K 1 w⟩
  choose v s lk using ex
  choose j hj using fun w => Multivectors.PlacesOfLimitFields.exists_emb hL (lk w)
  have nm (w x) : Algebra.norm ℚ_[p] (Blk.normAlong (j w) x).1 = Algebra.norm ℚ_[p] x.1 := by
    let _ := (j w).toAlgebra
    have : IsScalarTower ℚ_[p] (v w).K w.K := .of_algHom (j w)
    exact Algebra.norm_norm (S := (v w).K)
  have ex (w) : ∃ σ : Equiv.Perm (Fin W.N), ∀ i x, J₁.η w (σ i) x = J.η (v w) i (Blk.normAlong (j w) x) := by
    refine one.exists_perm one₁ gen (Blk.normAlong (j w)) (nm w) (Multivectors.PlacesOfLimitFields.comp_eq hL (lk w) (hj w) _ _ fun g => ?_) ?_
    · rw [u.cen_eq h r]; exact congrArg (cen B K π) (Subtype.ext (show g.1 = 1 * g.1 * 1⁻¹ by simp))
    have m := (J.emb.isSetSeq h.field (v w) fun m => (J₁.e w m)⁻¹ • B.v₀).1 (by
      simp only [Multivectors.Par.place_eq]
      rw [Hecke.ofSeq_inducedPlace, ← B.pr_eq_iff_place_mem_prime, (v w).prime_of_embedding_eq, ← Multivectors.PlacesOfLimitFields.placeProj_eq_of_link (lk w), B.pr_eq_iff_exists_mul]
      exact ⟨1, _, r.le (J₁.emb w), by simp⟩)
    exact ((rootsUp h r u gen k (Multivectors.Par.ofSeq_mem (B := B) (J₁.e w))).and m).mono fun _ k => k.1.of_mem k.2
  choose σ hσ using ex
  obtain ⟨J₂, one₂, e₂⟩ := one₁.perm σ
  have bs {M : LimitField p} (η : BlockCharacters W.N B M C) (v i x) : (Multivectors.base W 1 η v i x).1 =
      η v i x * algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] x.1)) ^ W.top := by
    let ev : (v.Kˣ →ₜ* Cˣ) →* C := ⟨⟨fun χ => χ x, rfl⟩, fun _ _ => rfl⟩
    change ev (Multivectors.base W 1 η v i) = _
    rw [Multivectors.base, ev.map_mul, ev.map_mul, ev.map_pow, map_prod ev, Algebra.norm_eq_prod_embeddings, map_prod]
    exact congrArg (· * _) ((congrArg _ (Blk.cp p C).map_one).trans (mul_one _))
  refine ⟨J₂, one₂, r.le, fun _ _ _ _ => (mul_one _).symm, continuousOn_const, fun w i t => ?_⟩
  have m : (s w)⁻¹ * t * s w ∈ Blk.weil (v w).K := (Multivectors.PlacesOfLimitFields.loc_eq hL (lk w) (Blk.weilToGalois t)).1
  refine .trans (Units.ext ?_) ((hc.eq (v w) i ⟨_, m⟩).trans (congrArg (· * 1) ?_))
  · rw [bs, bs, Blk.recip_conj (hj w), nm]
    exact congrArg (fun x : ℂ_[p]ˣ => algebraMap ℂ_[p] C x * _) ((DFunLike.congr_fun (e₂ w i) _).trans (hσ w i _))
  obtain ⟨l, hl, e⟩ := lk w
  have a := c.inv (s w) (v w).emb i _ (B.loc K (v w).emb ⟨gal ((s w)⁻¹ * t * s w), m⟩).2
  rw [Base.coe_loc, Base.dec_apply, ← mul_assoc, mul_inv_cancel_left] at a
  rw [e, mul_one, c.inv _ _ i l hl, ← mul_left_inj (c.c (s w) (v w).emb i), ← c.mul, ← a, mul_comm, ← c.mul]
  simp [mul_assoc]

end ArtinSoluble.L.Purity₂.Mod
