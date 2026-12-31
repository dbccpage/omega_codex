import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Blk (Weil weil gal recip H Conj ofChar)
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] {c : Cocycle N B K C} {χ χ' : 𝔾 p → Cˣ} {δ δ' : BlockCharacters N B L C}

theorem Cocycle.IsBlk.fits (h : c.IsBlk χ δ) (v : B.PrimesAboveP L) (i) : c.Fits v.emb i (δ v i) (χ ∘ B.dec v.emb) :=
  have le := (B.fixingSubgroup_fld L v.emb).le
  ⟨inferInstance, fun _ m => h.le (le m), (h.isChar.comap (B.dec v.emb).toMonoidHom).mono le, h.cont.comp (B.dec _).continuous.continuousOn le, h.eq v i⟩

theorem Cocycle.IsBlk.unique (h : c.IsBlk χ δ) (h' : c.IsBlk χ' δ') {v : B.PrimesAboveP L} (s : SameAt L.toSubgroup (B.place v.emb) χ χ') : δ v = δ' v :=
  funext fun i => DFunLike.ext _ _ (Blk.recip_surjective.forall.2 fun w => by
    rw [h.eq, h'.eq, s (B.dec v.emb (gal w.1)) ((B.fixingSubgroup_fld L v.emb).le w.2) (B.mem_D.2 ⟨_, rfl⟩)])

theorem FieldPositions.rep_comp (F : PField p) [FiniteDimensional ℚ_[p] F] (j) : (gal (rep F j)).toAlgHom.comp F.val = Multivectors.enum F true j :=
  AlgHom.ext (Classical.epsilon_spec (Blk.exists_weil_emb (Multivectors.enum F true j)))

theorem FieldPositions.mem_orb {r r' : Row p N} : r' ∈ orb L.toSubgroup r ↔ (r.g : 𝔾 p ⧸ L.toSubgroup) = r'.g ∧ r.i = r'.i :=
  ⟨by rintro ⟨l, m, rfl⟩; exact ⟨(QuotientGroup.mk_mul_of_mem _ (inv_mem m)).symm, rfl⟩,
    fun h => ⟨_, QuotientGroup.eq.1 h.1.symm, Row.ext (by simp) h.2⟩⟩

theorem FieldPositions.affine {k ι : Type} [Field k] [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (z : MultilinearMap k M k)
    (y d : ∀ i, M i) (h : ∀ a b, a ≠ b → ∀ w : ∀ i, M i, w a = d a → w b = d b → z w = 0) (t : k) : z (y + t • d) = z y + t * (z (y + d) - z y) := by
  classical
  have e (t : k) : z (y + t • d) = ∑ s : Finset ι, t ^ s.card * z (s.piecewise d y) := by
    rw [add_comm, z.map_add_univ]
    refine Finset.sum_congr rfl fun s _ => .trans (congrArg z (funext fun i => ?_)) ((z.map_piecewise_smul (fun _ => t) (s.piecewise d y) s).trans (by simp))
    by_cases m : i ∈ s <;> simp [m]
  suffices z (y + t • d) = z (y + (0 : k) • d) + t * (z (y + (1 : k) • d) - z (y + (0 : k) • d)) by simpa
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain c | c | c : s.card = 0 ∨ s.card = 1 ∨ 1 < s.card := by omega
  · simp [c]
  · simp [c]
  obtain ⟨a, ha, b, hb, n⟩ := Finset.one_lt_card.1 c
  simp [h a b n (s.piecewise d y) (by simp [ha]) (by simp [hb])]

theorem place_row (a : Multivectors.Slot N fun v : B.PrimesAboveP L => v.K) : B.place (row a).g = B.place a.1.emb := B.place_eq_iff.2 ⟨_, rfl⟩

theorem row_inj [B.Over L.toSubgroup] {a a' : Multivectors.Slot N fun v : B.PrimesAboveP L => v.K} (h : row a' ∈ orb L.toSubgroup (row a)) : a = a' := by
  obtain ⟨e, he⟩ := B.exists_embEquiv L
  obtain ⟨v, i, j⟩ := a
  obtain ⟨v', i', j'⟩ := a'
  simp only [FieldPositions.mem_orb, row, ← he, FieldPositions.rep_comp, e.injective.eq_iff, Sigma.mk.inj_iff] at h
  obtain ⟨⟨rfl, h⟩, rfl⟩ := h
  cases @(Multivectors.enum_bijective v.K).1.1 (true, j) (true, j') (eq_of_heq h); rfl

variable (L) in
theorem mem_E₀_iff [B.Over L.toSubgroup] (r : Row p N) : r.g ∈ B.E₀ ↔ ∃ a : Multivectors.Slot N fun v : B.PrimesAboveP L => v.K, r ∈ orb L.toSubgroup (row a) := by
  obtain ⟨e, he⟩ := B.exists_embEquiv L
  have key {v : B.PrimesAboveP L} {σ} (h : e ⟨v, σ⟩ = r.g) : side σ = true ↔ r.g ∈ B.E₀ := by
    obtain ⟨s, k⟩ := Blk.exists_weil_emb σ
    obtain rfl : (gal s).toAlgHom.comp v.K.val = σ := AlgHom.ext k
    rw [he, QuotientGroup.eq] at h
    have := B.E₀.toSubgroup.mul_mem_cancel_right (y := B.dec₀ (gal s) * v.emb) (Base.Over.le_E₀ h)
    rw [mul_inv_cancel_left] at this
    rw [B.side_eq v.emb_mem]; simpa [Base.side] using this.symm
  simp only [FieldPositions.mem_orb, row, ← he, FieldPositions.rep_comp]
  refine ⟨fun m => ?_, fun ⟨a, h, _⟩ => (key h).1 ((Multivectors.enum_bijective _).2 _ _)⟩
  obtain ⟨⟨v, σ⟩, h⟩ := e.surjective r.g
  obtain ⟨⟨t, j⟩, rfl⟩ := (Multivectors.enum_bijective v.K).1.2 σ
  obtain rfl : t = true := ((Multivectors.enum_bijective v.K).2 t j).symm.trans ((key h).2 m)
  exact ⟨⟨v, r.i, j⟩, h, rfl⟩

namespace Space
variable (E : Space c)

theorem exists_pt [B.Over L.toSubgroup] (h : c.IsBlk χ δ) (y : Multivectors.Position δ) :
    ∃ x, Inv L.toSubgroup x ∧ E.pos δ x = y ∧ ∀ r, x r ≠ 0 → ∃ a, y a ≠ 0 ∧ r ∈ orb L.toSubgroup (row a) := by
  classical
  refine ⟨fun r => ∑ a, if r ∈ orb L.toSubgroup (row a) then E.σ (gal (rep _ a.2.2)) (E.inc a.1.emb a.2.1 _ (y a)) else 0,
    fun l m r => by simp only [smul_mem_orb m], funext fun a => ?_, fun r n => ?_⟩
  · rw [pos_apply, Fintype.sum_eq_single a fun b n => if_neg (mt row_inj n), if_pos mem_orb_self, Representation.inv_self_apply, E.proj_inc (h.fits _ _)]
  · obtain ⟨a, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact ⟨a, fun z => n (by simp only [z, map_zero, ite_self]), by_contra fun k => n (if_neg k)⟩

theorem pos_col {e} (m : e ∈ E.cols) (φ : Row p N → C) (a) : E.pos δ (φ • e) a = φ (row a) • E.proj a.1.emb a.2.1 _ (e ⟨a.1.emb, a.2.1⟩) := by
  rw [pos_apply, Pi.smul_apply', map_smul, map_smul, show e (row a) = _ from m _ _ _, Representation.inv_self_apply]

theorem isForm (h : c.IsBlk χ δ) {z : Multivectors.Multi δ} (alt : Multivectors.Alt z) : E.pre.IsForm L.toSubgroup χ fun x => z (E.pos δ x) where
  finite := inferInstance
  isChar := h.isChar
  affine x s φ e _ hφ he t := by
    simp only [LinearMap.map_add, LinearMap.map_smul]
    refine FieldPositions.affine z _ _ (fun a b n w ha hb => by_contra fun k => ?_) t
    have o {a} (q : w a = E.pos δ (φ • e) a) : φ (row a) ≠ 0 := fun z' => k (z.map_coord_zero a (by rw [q, E.pos_col he.mem, z', zero_smul]))
    obtain ⟨l, m, q⟩ := orb_subset (orb_symm (not_imp_comm.1 (hφ.on _) (o ha))) (not_imp_comm.1 (hφ.on _) (o hb))
    have pv := (B.isReps L).inj a.1 b.1 l m (by simpa only [Site.smul_v, place_row] using congrArg Site.v q)
    obtain ⟨v, i, j⟩ := a
    obtain ⟨v', i', j'⟩ := b
    obtain rfl : v = v' := pv
    obtain rfl : i = i' := congrArg Site.i q
    classical
    have := alt (fun a => (if φ (row a) = 0 then 1 else (φ (row a))⁻¹) • w a) v i j j' (fun q => n (q ▸ rfl)) (by
      simp only [if_neg (o ha), if_neg (o hb), ha, hb, E.pos_col he.mem, inv_smul_smul₀ (o ha), inv_smul_smul₀ (o hb)])
    rw [z.map_smul_univ] at this
    exact smul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => by split_ifs with q; exacts [one_ne_zero, inv_ne_zero q]) k this
  null x x' _ _ n := congrArg z <| sub_eq_zero.1 <| (map_sub _ _ _).symm.trans <| funext fun a => by
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (E.proj a.1.emb a.2.1 (δ a.1 a.2.1) ∘ₗ E.σ (gal (rep _ a.2.2))⁻¹)) ((E.null_eq h.isChar _).le (n (row a)))
    rintro _ ⟨u, m : B.dec (row a).g u ∈ L, v, rfl⟩
    have e : B.dec (row a).g u = B.dec a.1.emb ((gal (rep _ a.2.2))⁻¹ * u * gal (rep _ a.2.2)) := by simp [B.dec_apply, row, mul_assoc]
    rw [e] at m
    have := E.proj_σ (h.fits a.1 a.2.1) _ ((B.fixingSubgroup_fld L _).ge m) (E.σ (gal (rep _ a.2.2))⁻¹ v)
    simpa [e, sub_eq_zero] using this

end Space
end ArtinSoluble.L.Purity₂.Mod
