import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.Basic
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistedRepresentation.ExteriorPower

noncomputable section
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
open scoped Polynomial TensorProduct Matrix
namespace ArtinAllFieldsProofs.TwistedDualRep.Loc
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {V V' : PadicHodge.LRep p n} {u : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ}

structure IsFiniteOrderTwistOn (H : Subgroup (PadicHodge.Γ p)) (V V' : PadicHodge.LRep p n) (u : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) : Prop where
  op : IsOpen (H : Set (PadicHodge.Γ p))
  mul : ∀ a ∈ H, ∀ b ∈ H, u (a * b) = u a * u b
  cont : ContinuousOn (fun g => (u g : PadicHodge.Qp p)) H
  fin : ∃ m, 0 < m ∧ ∀ g ∈ H, u g ^ m = 1
  eq : ∀ g ∈ H, (V' g).val = (u g : PadicHodge.Qp p) • (V g).val

theorem IsFiniteOrderTwistOn.one (h : IsFiniteOrderTwistOn H V V' u) : u 1 = 1 :=
  mul_eq_left.1 ((h.mul 1 (one_mem _) 1 (one_mem _)).symm.trans (by rw [mul_one]))

def IsFiniteOrderTwistOn.ker (h : IsFiniteOrderTwistOn H V V' u) : Subgroup (PadicHodge.Γ p) where
  carrier := {g | g ∈ H ∧ u g = 1}
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by rw [h.mul a ha.1 b hb.1, ha.2, hb.2, mul_one]⟩
  one_mem' := ⟨H.one_mem, h.one⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
    have e := h.mul a⁻¹ (H.inv_mem ha.1) a ha.1
    rwa [inv_mul_cancel, h.one, ha.2, mul_one, eq_comm] at e⟩

theorem IsFiniteOrderTwistOn.ker_le (h : IsFiniteOrderTwistOn H V V' u) : h.ker ≤ H := fun _ hg => hg.1

theorem IsFiniteOrderTwistOn.ker_open (h : IsFiniteOrderTwistOn H V V' u) : IsOpen (h.ker : Set (PadicHodge.Γ p)) := by
  classical
  obtain ⟨m, hm, hfin⟩ := h.fin
  let S : Finset (PadicHodge.Qp p) := (Polynomial.nthRoots m (1 : PadicHodge.Qp p)).toFinset.erase 1
  have e : (h.ker : Set (PadicHodge.Γ p)) = (H : Set (PadicHodge.Γ p)) ∩ (fun g => (u g : PadicHodge.Qp p)) ⁻¹' (S : Set (PadicHodge.Qp p))ᶜ := by
    ext g
    refine ⟨fun ⟨a, b⟩ => ⟨a, by simp [S, b]⟩, fun ⟨a, b⟩ => ⟨a, Units.ext ?_⟩⟩
    by_contra ne
    refine b ?_
    simp only [S, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hm, Set.mem_singleton_iff]
    exact ⟨by simpa using congrArg Units.val (hfin g a), ne⟩
  rw [e]
  exact h.cont.isOpen_inter_preimage h.op S.finite_toSet.isClosed.isOpen_compl

theorem IsFiniteOrderTwistOn.eq_ker (h : IsFiniteOrderTwistOn H V V' u) : ∀ g ∈ h.ker, V' g = V g := fun g hg => Units.ext (by rw [h.eq g hg.1, hg.2, Units.val_one, one_smul])

theorem IsFiniteOrderTwistOn.isRepL (h : IsFiniteOrderTwistOn H V V' u) (hV : PadicHodge.IsRepL H V) : PadicHodge.IsRepL H V' := by
  refine ⟨h.op, fun a ha b hb => Units.ext ?_, ((h.cont.smul hV.2.2).congr fun g hg => h.eq g hg)⟩
  rw [Units.val_mul, h.eq _ (H.mul_mem ha hb), h.eq a ha, h.eq b hb, h.mul a ha b hb, hV.2.1 a ha b hb]
  simp [smul_smul, mul_comm]

theorem IsFiniteOrderTwistOn.act_eq (h : IsFiniteOrderTwistOn H V V' u) {R B : Type} [CommRing R] [CommRing B] [Algebra R (PadicHodge.Qp p)] [Algebra R B]
    (σ : PadicHodge.Γ p → B →ₐ[R] B) {g : PadicHodge.Γ p} (hg : g ∈ H) (W : Matrix (Fin n) (Fin n) (PadicHodge.Qp p ⊗[R] B)) :
    PadicHodge.act σ V' g W = (u g : PadicHodge.Qp p) • PadicHodge.act σ V g W := by
  simp only [PadicHodge.act, h.eq g hg]
  rw [Matrix.map_smul _ _ (fun a => ?_), Matrix.smul_mul]
  rw [smul_eq_mul, map_mul, Algebra.smul_def]

theorem IsFiniteOrderTwistOn.isWeilDeligne_twist (h : IsFiniteOrderTwistOn H V V' u) {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (hw : PadicHodge.IsWeilDeligneRepOf H V r N) : PadicHodge.IsWeilDeligneRepOf H V' (fun g => (u g : PadicHodge.Qp p) • r g) N := by
  obtain ⟨hV, H', W, op, le, fix, nil, deg⟩ := hw
  refine ⟨h.isRepL hV, H' ⊓ h.ker, W, op.inter h.ker_open, inf_le_left.trans le, fun g hg => ?_, nil, fun g hg a b d => ?_⟩
  · rw [h.act_eq _ hg.2.1, hg.2.2, Units.val_one, one_smul, fix g hg.1]
  · have it : ∀ (k : ℕ) (c : PadicHodge.Qp p) (M : Matrix (Fin n) (Fin n) (PadicHodge.Qp p ⊗[ℤ_[p]] PadicHodge.Bst p)),
        (c • M).map (⇑(PadicHodge.algClosureTensorMap PadicHodge.φS))^[k] = c • M.map (⇑(PadicHodge.algClosureTensorMap PadicHodge.φS))^[k] := by
      intro k c M
      refine Matrix.map_smul _ _ (fun z => ?_) _
      induction k generalizing z with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_smul, ih]
    rw [h.act_eq _ hg, it, deg g hg a b d, Matrix.map_smul _ _ (fun z => ?_), Matrix.mul_smul]
    rw [smul_eq_mul, map_mul, Algebra.smul_def]

theorem IsFiniteOrderTwistOn.wdIrr (h : IsFiniteOrderTwistOn H V V' u) {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (hw : IsWeilDeligneIrreducible H r) :
    IsWeilDeligneIrreducible H (fun g => (u g : PadicHodge.Qp p) • r g) := by
  rw [IsWeilDeligneIrreducible, eq_top_iff] at hw ⊢
  refine hw.trans (Submodule.span_le.2 ?_)
  rintro M ⟨γ, hγ, a, b, d, rfl⟩
  rw [← inv_smul_smul₀ (u γ).ne_zero (r γ)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hγ, a, b, d, rfl⟩)

theorem IsFiniteOrderTwistOn.crys (h : IsFiniteOrderTwistOn H V V' u) (hu : ∀ g ∈ H, PadicHodge.Deg g 0 0 → u g = 1) (hc : PadicHodge.Crys H V) :
    PadicHodge.Crys H V' := by
  let d : PadicHodge.LRep p 1 := fun g => Units.map (algebraMap (PadicHodge.Qp p) (Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p))).toMonoidHom (u g)
  have hd : PadicHodge.IsRepL H d := by
    refine ⟨h.op, fun a ha b hb => by simp only [d, h.mul a ha b hb, map_mul], ?_⟩
    exact (continuous_algebraMap (PadicHodge.Qp p) (Matrix (Fin 1) (Fin 1) (PadicHodge.Qp p))).comp_continuousOn h.cont
  obtain ⟨⟨-, W₁, hW₁⟩, -⟩ := (PadicHodge.local_admissibility_laws p).unr 1 H d hd fun g hg d0 => by simp only [d, hu g hg d0, map_one]
  obtain ⟨hV, W, hW⟩ := hc
  have hw : IsUnit (W₁.val 0 0) := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 W₁.isUnit
    rwa [Matrix.det_fin_one] at this
  refine ⟨h.isRepL hV, Units.map (algebraMap _ _).toMonoidHom hw.unit * W, fun g hg => ?_⟩
  have e1 := congrFun₂ (hW₁ g hg) 0 0
  simp only [PadicHodge.act, d, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, Matrix.algebraMap_matrix_apply, if_pos] at e1
  rw [h.act_eq _ hg, Units.val_mul]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, IsUnit.unit_spec, ← Algebra.smul_def, PadicHodge.act]
  erw [Matrix.map_smul' _ _ _ (fun a b => map_mul _ a b), Matrix.mul_smul, ← smul_assoc]
  · rw [show (u g : PadicHodge.Qp p) • PadicHodge.algClosureTensorMap (PadicHodge.σB g) (W₁.val 0 0) = W₁.val 0 0 by rw [Algebra.smul_def]; exact e1]
    exact congrArg _ (hW g hg)

theorem IsFiniteOrderTwistOn.hasHodgeTate_twist (h : IsFiniteOrderTwistOn H V V' u) (hu : ∀ g ∈ H, PadicHodge.Deg g 0 0 → u g = 1) (hc : PadicHodge.Crys H V) {γ : PadicHodge.Γ p}
    {M : Multiset ℤ} (hM : PadicHodge.HasHT H V γ M) : PadicHodge.HasHT H V' γ M := by
  have L := PadicHodge.local_admissibility_laws p
  have key : ∀ {U : PadicHodge.LRep p n}, PadicHodge.Crys H U → (∀ g ∈ h.ker, U g = V g) →
      (PadicHodge.HasHT H U γ M ↔ PadicHodge.HasHT h.ker V γ M) := fun {U} hU e => by
    have := ((L.res n H h.ker U V 1 1 h.ker_open (fun g hg => by simpa using h.ker_le hg)
      (fun g hg => by simp [e g hg])).2.2.2.1 (L.hodgeTateOfDeRham n H U (L.cris_dR n H U hU))).2 γ M
    rwa [mul_one] at this
  exact (key (h.crys hu hc) h.eq_ker).2 ((key hc fun _ _ => rfl).1 hM)

theorem norm_eq_one {c : PadicHodge.Qp p} {m : ℕ} (hm : 0 < m) (e : c ^ m = 1) : ‖c‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg c) hm.ne').1 (by rw [← norm_pow, e, norm_one])

theorem IsFiniteOrderTwistOn.slopes (h : IsFiniteOrderTwistOn H V V' u) {s : Multiset ℝ} (hs : ArtinGalois.Data.Slopes H V s) : ArtinGalois.Data.Slopes H V' s := by
  obtain ⟨r, N, hw, hr⟩ := hs
  obtain ⟨m, hm, hfin⟩ := h.fin
  refine ⟨_, N, h.isWeilDeligne_twist hw, fun γ hγ f hf d => ?_⟩
  rw [hr γ hγ f hf d, charpoly_smul, Polynomial.roots_scaleRoots _ (u γ).ne_zero.isUnit, Multiset.map_map]
  refine Multiset.map_congr rfl fun α _ => ?_
  have : ‖(u γ : PadicHodge.Qp p)‖ = 1 := norm_eq_one hm (by simpa using congrArg Units.val (hfin γ hγ))
  simp [norm_mul, this]

theorem twistedExteriorPower_val (U : PadicHodge.LRep p n) (κ i : ℕ) (g : PadicHodge.Γ p) :
    (ArtinGalois.Data.TwistedExteriorPower κ i U g).val = (DworkFamily.St.localCyclotomicCharacter g : PadicHodge.Qp p) ^ (κ * i * (n - i) / 2) •
      (ArtinGalois.Data.exteriorPowerMatrix₂ i (U g).val).submatrix (Fintype.equivFin { I : Finset (Fin n) // I.card = i }).symm
        (Fintype.equivFin { I : Finset (Fin n) // I.card = i }).symm := by
  unfold ArtinGalois.Data.TwistedExteriorPower
  rw [dif_pos]
  · rfl
  · exact ((Matrix.isUnit_submatrix_equiv _ _).2 (Ext.isUnit_exteriorPowerMatrix i (U g).isUnit)).smul ((DworkFamily.St.localCyclotomicCharacter g).isUnit.pow _).unit

theorem IsFiniteOrderTwistOn.wi (h : IsFiniteOrderTwistOn H V V' u) (κ i : ℕ) : IsFiniteOrderTwistOn H (ArtinGalois.Data.TwistedExteriorPower κ i V) (ArtinGalois.Data.TwistedExteriorPower κ i V') (fun g => u g ^ i) := by
  obtain ⟨m, hm, hfin⟩ := h.fin
  refine ⟨h.op, fun a ha b hb => by rw [h.mul a ha b hb, mul_pow],
    (h.cont.pow i).congr fun g _ => by simp, ⟨m, hm, fun g hg => by rw [← pow_mul, mul_comm, pow_mul, hfin g hg, one_pow]⟩,
    fun g hg => ?_⟩
  have e : ArtinGalois.Data.exteriorPowerMatrix₂ i (V' g).val = ((u g : PadicHodge.Qp p) ^ i) • ArtinGalois.Data.exteriorPowerMatrix₂ i (V g).val := by
    ext I J
    rw [h.eq g hg]
    simp only [ArtinGalois.Data.exteriorPowerMatrix₂, Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, Matrix.det_smul, Fintype.card_fin]
  rw [twistedExteriorPower_val, twistedExteriorPower_val, e, Matrix.submatrix_smul]
  exact smul_comm ((DworkFamily.St.localCyclotomicCharacter g : PadicHodge.Qp p) ^ (κ * i * (n - i) / 2)) ((u g : PadicHodge.Qp p) ^ i) ((ArtinGalois.Data.exteriorPowerMatrix₂ i (V g).val).submatrix (Fintype.equivFin { I : Finset (Fin n) // I.card = i }).symm
    (Fintype.equivFin { I : Finset (Fin n) // I.card = i }).symm)

end ArtinAllFieldsProofs.TwistedDualRep.Loc
