import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Local
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Lift
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Shapiro
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Matrix
open Gal
open ArtinSoluble.L.Blk (Weil gal deg)
open ArtinAllFields.EF.MC.Det (moduleFormValue mval_mvec_eq_sum_smul)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K F : Fld E} [B.Over K.G] {ι Λ A : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [CommRing A] {S : K.Lev} {t : Bool} {j : Blk.Unr p →+* Λ} {f : Λ →+* A} {ρ : MatRep K.G ι Λ}
  {U : OpenNormalSubgroup (𝔾 p)} (le : F.G ≤ K.G)

include le in
theorem exists_prime (v : B.PrimesAboveP K.K) (a : RelativeCosets K.G F.G) : ∃ (w : B.PrimesAboveP F.K) (s : K.G) (γ : Weil p), s • a = org ∧ (deg γ).bodd = false ∧
    ∀ g, B.dec w.emb ((gal γ)⁻¹ * g * gal γ) = s * B.dec v.emb g * (s : 𝔾 p)⁻¹ := by
  have : B.Over F.G := .mono ‹_› le
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨w, hw⟩ : ∃ w : B.PrimesAboveP F.K, B.pr F.K w.emb = B.pr F.K (v.emb * a) := ⟨_, Base.PrimesAboveP.prime_of_embedding_eq _⟩
  obtain ⟨σ, x, hx, e⟩ := B.pr_eq_iff_exists_mul.1 hw
  obtain ⟨γ, hγ⟩ := Blk.exists_weil_emb (σ.toAlgHom.comp w.K.val)
  have m : (B.dec₀ (gal γ) * w.emb)⁻¹ * (v.emb * a) ∈ F.G := by
    rw [e, ← mul_assoc]; exact mul_mem (QuotientGroup.eq.1 (B.emb_eq_iff.1 (AlgHom.ext hγ : (gal γ).toAlgHom.comp w.K.val = σ.toAlgHom.comp w.K.val))) hx
  refine ⟨w, ⟨_, le m⟩ * a⁻¹, γ, .trans (by simp [org]; rfl) (inclusion_smul_org_eq_org le ⟨_, m⟩), ?_, fun g => by simp [B.dec_apply, mul_assoc]⟩
  have k : B.dec₀ (gal γ) * w.emb ∈ B.E₀ :=
    inv_mem_iff.1 ((mul_mem_cancel_right (mul_mem v.emb_mem (Base.Over.le_E₀ (B := B) a.2))).1 (Base.Over.le_E₀ (B := B) m))
  simpa [Base.side, k] using (Blk.side_eq (σ := (gal γ).toAlgHom.comp w.K.val) fun x : w.K => Eq.refl (gal γ x)).symm.trans (B.side_eq (L := F.K) w.emb_mem (gal γ))

variable (t j f ρ U) in
def From (v : B.PrimesAboveP K.K) (d : Form v.K.fixingSubgroup ι A) : Prop :=
  ∃ (K' : PField p) (_ : FiniteDimensional ℚ_[p] K') (_ : HasQuad K') (φ : K'.fixingSubgroup →* v.K.fixingSubgroup) (c : _),
    (∀ g, (φ g).1 = g) ∧ (∀ g : K'.fixingSubgroup, B.dec v.emb g ∈ U) ∧ IsForm t j f ((cpt ρ v).pull φ) c ∧ d = Form.push φ c

variable [IsCNL A] [PComplete p Λ] {v : B.PrimesAboveP K.K}

variable (U) in
theorem exists_from {c : Half v × ι → _} (k : IsPos t j f (cpt ρ v) c) (h : AtEdge f (cpt ρ v)) (i) :
    ∃ d, From t j f ρ U v d ∧ d.on f (cpt ρ v) = (c i).on f (cpt ρ v) := by
  let L : LimitField p := K.K ⊓ U.toOpenSubgroup
  have : B.Over L.toSubgroup := .mono ‹_› inf_le_left
  have m (L g) : g ∈ (B.fld L v.emb).fixingSubgroup ↔ B.dec v.emb g ∈ L := SetLike.ext_iff.1 (B.fixingSubgroup_fld ..) g
  have le : (B.fld L v.emb).fixingSubgroup ≤ v.K.fixingSubgroup := fun g k => (m ..).2 ((m ..).1 k).1
  obtain ⟨d, a, e⟩ := exists_lift k K.odd h (Subgroup.inclusion le) (fun _ => rfl) (fun n g =>
    ⟨⟨g.1⁻¹ * n * g, (m ..).2 ⟨(m ..).1 (g⁻¹ * Subgroup.inclusion le n * g).2, by
      simp only [map_mul, map_inv]; exact U.isNormal'.conj_mem' _ ((m ..).1 n.2).2 _⟩⟩, Subtype.ext (by simp [mul_assoc])⟩) i
  exact ⟨_, ⟨_, inferInstance, inferInstance, Subgroup.inclusion le, d, fun _ => rfl, fun g => ((m ..).1 g.2).2, a, rfl⟩, e⟩

set_option maxHeartbeats 600000 in
theorem From.row [Algebra Λ A] {d} (k : From t j (algebraMap Λ A) ρ U v d) (edge : AtEdge (algebraMap Λ A) (cpt ρ v)) (a : RelativeCosets K.G F.G)
    {z} (hz : z ∈ tames S) : ∃ l : F.G, ∀ (χ : F.G →* Λˣ) (c : Conds B F ι A), (∀ g ∈ U, ∃ m, χ ⟨g, m⟩ = 1) → ((ρ.res le).twist χ).IsRep Λ S.set →
      (∀ w, AtEdge (algebraMap Λ A) (cpt ((ρ.res le).twist χ) w) ∧ IsPos t j (algebraMap Λ A) (cpt ((ρ.res le).twist χ) w) (c w)) →
      ∃ m : Idx B F ι → A, ∀ η : F.G →* Λˣ, (∀ w : B.PrimesAboveP F.K, cpt ((ρ.res le).twist η) w = cpt ((ρ.res le).twist χ) w) →
        ∀ (M : Type) [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower Λ A M], ∀ b ∈ (kron ρ (mon _ η)).H1 Λ S.set (tames S) M,
          (moduleFormValue d fun g i => b (z, B.loc K.K v.emb g • z) (i, a)) =
            ∑ k, (algebraMap Λ A (η l) * m k) • moduleFormValue (c k.1 k.2) fun g i => b (z, B.loc F.K k.1.emb g • z) (i, org) := by
  have st (g : K.G) (z) (m : z ∈ tames S) : g • z ∈ tames S := (Det.defect B hz).stable g g.2 z m
  have st' (g : F.G) (z) (m : z ∈ tames S) : g • z ∈ tames S := st (Subgroup.inclusion le g) z m
  have : B.Over F.G := .mono ‹_› le
  obtain ⟨w, s, γ, sa, par, dec⟩ := exists_prime le v a
  obtain ⟨K', _, _, φ, d, hφ, deep, form, rfl⟩ := k
  refine ⟨cc s⁻¹ org, fun χ c triv rep pos => ?_⟩
  obtain ⟨ed, pos⟩ := pos w
  choose mem one using fun g : K'.fixingSubgroup => triv (B.dec w.emb ((gal γ)⁻¹ * g * gal γ)) (by rw [dec]; exact U.isNormal'.conj_mem _ (deep g) s)
  obtain ⟨ψ, hψ, one, conj⟩ : ∃ ψ : K'.fixingSubgroup →* w.K.fixingSubgroup, (∀ g, (ψ g).1 = (gal γ)⁻¹ * g * gal γ) ∧ (∀ g, χ (B.loc F.K w.emb (ψ g)) = 1) ∧
      ∀ g, Subgroup.inclusion le (B.loc F.K w.emb (ψ g)) = s * B.loc K.K v.emb (φ g) * s⁻¹ :=
    ⟨.mk' (fun g => ⟨(gal γ)⁻¹ * g * gal γ, (B.fixingSubgroup_fld ..).ge (mem g)⟩) fun _ _ => Subtype.ext (by simp [mul_assoc]), fun _ => rfl, one,
      fun g => Subtype.ext ((dec g).trans (by simp [hφ]))⟩
  replace form := form.comp (X := ρ s⁻¹) K.odd (edge.pull (s := 1) (by simp [hφ])) (ed.pull hψ) fun g => by
    change ρ (B.loc K.K v.emb (φ g)) * _ = _ * (χ (B.loc F.K w.emb (ψ g)) : Λ) • ρ (Subgroup.inclusion le (B.loc F.K w.emb (ψ g)))
    rw [one, conj, Units.val_one, one_smul, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel_left]
  obtain ⟨m, hm⟩ := (pos.isForm_iff K.odd ed).1 (.push (d := d.comp ((ρ s⁻¹).map (algebraMap Λ A))) (by rwa [par, Bool.xor_false]) K.odd ed hψ)
  refine ⟨fun k => Pi.single (M := fun w : B.PrimesAboveP F.K => Half w × ι → A) w m k.1 k.2, fun η loc M _ _ _ _ b (hb : IsSymbol ..) => ?_⟩
  have sb := symbol_down le hb
  have coc := sb.cocycle st' (st s z hz)
  have key := Det.mval_eq_sum_of_on_eq_sum (S := S.above le) (b := fun g i => b (s • z, B.loc F.K w.emb g • s • z) (i, org)) rep ed.regular
    (by rw [← loc w]; exact ⟨fun g k => by rw [map_mul]; exact coc.mul .., coc.cont.comp (B.loc F.K w.emb).continuous, by simp⟩) hm
  have base (k) : (moduleFormValue (c w k) fun g i => b (s • z, B.loc F.K w.emb g • s • z) (i, org)) = moduleFormValue (c w k) fun g i => b (z, B.loc F.K w.emb g • z) (i, org) := by
    rw [← sub_eq_zero, ← mval_coboundary_eq_zero (pos.cycle k) fun i => b (z, s • z) (i, org), ← loc w]
    simp only [moduleFormValue, ← Finsupp.sum_sub, ← smul_sub, matVec_map_algebraMap]
    refine Finsupp.sum_congr fun g _ => congrArg _ (.trans ?_ congr($(sb.equiv (B.loc F.K w.emb g.1) z (s • z)) g.2 - b (z, s • z) (g.2, org)))
    rw [sub_eq_sub_iff_add_eq_add, add_comm, add_comm (b (_ • z, _) _)]
    exact congrFun ((hb.add _ hz _ (st s _ hz) _ (st' _ _ (st s _ hz))).trans (hb.add _ hz _ (st' _ _ hz) _ (st' _ _ (st s _ hz))).symm) _
  rw [Fintype.sum_sigma, Fintype.sum_eq_single w fun u n => by simp [Pi.single_eq_of_ne n]]
  simp only [base] at key
  simp only [Pi.single_eq_same, mul_smul, ← Finset.smul_sum, ← key, mval_push_eq_mval_comp, moduleValue_comp, algebraMap_smul, matVec_map_algebraMap]
  refine .trans (congrArg _ (funext₂ fun g i => ?_)) (map_mval_eq_mval_map (DistribSMul.toLinearMap A M (η (cc s⁻¹ org) : Λ)) d _).symm
  refine .trans ?_ (symbol_smul hb s⁻¹ (s • z) (Subgroup.inclusion le (B.loc F.K w.emb (ψ g)) • s • z) i org)
  rw [conj, ← sa]; simp only [mul_smul, inv_smul_smul]

end ArtinAllFields.EF.MC.XiInduction
