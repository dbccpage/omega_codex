import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartLocalOperators.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.LocalKernel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesKernel.TensorOperators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Topology
namespace ArtinAllFieldsProofs.PrincipalSeriesInjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Loc.IwahoriSchwartzHecke (Meets mk_eq meets_unip meets_diag meets_smul)
open ArtinSoluble.Z.K.Ad (ev_ext)

variable {p : ℕ} {K : Type} [Field K] [NumberField K] {ι : Type} {g : ι → Gen K}

variable (g) in
abbrev LF (j : ι) : Type := (g j).w.adicCompletion K

variable (p g) in
abbrev LocalPowerUnitsAt (j : ι) : Subgroup (LF g j)ˣ := (ArtinAllFields.Loc.units (LF g j)).map (powMonoidHom (p ^ depth p (g j).w))

theorem exists_idele_localComponent_eq (v : Pl K) (x : (v.adicCompletion K)ˣ) : ∃ a : (Af K)ˣ, evU v a = x ∧ ∀ w ≠ v, evU w a = 1 := by
  obtain ⟨y, hy, ky⟩ := HeckeOperators.exists_update v (1 : Af K) x.val
  obtain ⟨z, hz, kz⟩ := HeckeOperators.exists_update v (1 : Af K) x⁻¹.val
  have e : y * z = 1 := ev_ext fun w => by
    rcases eq_or_ne w v with rfl | n
    · simp [hy, hz]
    · simp [ky w n, kz w n]
  exact ⟨⟨y, z, e, mul_comm y z ▸ e⟩, Units.ext hy, fun w n => Units.ext ((ky w n).trans (map_one _))⟩

def ui (v : Pl K) : (v.adicCompletion K)ˣ →* (Af K)ˣ :=
  .mk' (fun x => (exists_idele_localComponent_eq v x).choose) fun x y => idele_ext fun w => by
    rcases eq_or_ne w v with rfl | n
    · simp [(exists_idele_localComponent_eq w _).choose_spec.1]
    · simp [(exists_idele_localComponent_eq v _).choose_spec.2 w n]

@[simp] theorem localComponent_singleIdele (v : Pl K) (x : (v.adicCompletion K)ˣ) : evU v (ui v x) = x := (exists_idele_localComponent_eq v x).choose_spec.1
theorem localComponent_singleIdele_of_ne {v w : Pl K} (h : w ≠ v) (x : (v.adicCompletion K)ˣ) : evU w (ui v x) = 1 := (exists_idele_localComponent_eq v x).choose_spec.2 w h

theorem ui_evU_eq_part_singleton (v : Pl K) (x : (Af K)ˣ) : ui v (evU v x) = part {v} x := idele_ext fun w => by
  rcases eq_or_ne w v with rfl | n
  · simp
  · simp [localComponent_singleIdele_of_ne n, n]

theorem eq_singleIdele_of_part_eq {v : Pl K} {x : (Af K)ˣ} (h : part {v} x = x) : x = ui v (evU v x) := by rw [ui_evU_eq_part_singleton, h]

variable [Fintype ι]

theorem exists_puts (inj : Function.Injective fun j => (g j).w) {N : ℕ} (f : ∀ j, GL (Fin N) (LF g j)) :
    ∃ a : GA K N, (∀ j, evG (g j).w a = f j) ∧ ∀ v, (∀ j, v ≠ (g j).w) → evG v a = 1 := by
  have : ∀ s : Finset ι, ∃ a : GA K N, (∀ j ∈ s, evG (g j).w a = f j) ∧ ∀ v, (∀ j ∈ s, v ≠ (g j).w) → evG v a = 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨a, ha, ha'⟩ := ih
      refine ⟨a * HeckeOperators.put (g i).w (f i), fun j hj => ?_, fun v hv => ?_⟩
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [ha' _ fun k hk => inj.ne (ne_of_mem_of_not_mem hk hi).symm]
        · simp [ha j hj, HeckeOperators.evG_put_of_ne (inj.ne (ne_of_mem_of_not_mem hj hi))]
      · simp [ha' v fun k hk => hv k (Finset.mem_insert_of_mem hk), HeckeOperators.evG_put_of_ne (hv i (Finset.mem_insert_self _ _))]
  obtain ⟨a, b, c⟩ := this Finset.univ
  exact ⟨a, fun j => b j (Finset.mem_univ j), fun v hv => c v fun j _ => hv j⟩

theorem localComponent_prod_singleIdele (inj : Function.Injective fun j => (g j).w) (f : ∀ j, (LF g j)ˣ) (j : ι) :
    evU (g j).w (∏ k, ui (g k).w (f k)) = f j := by
  rw [map_prod, Finset.prod_eq_single j (fun k _ hk => localComponent_singleIdele_of_ne (inj.ne hk.symm) _) (by simp)]
  exact localComponent_singleIdele _ _

theorem localComponent_prod_singleIdele_of_ne (f : ∀ j, (LF g j)ˣ) {v : Pl K} (hv : ∀ j, v ≠ (g j).w) : evU v (∏ k, ui (g k).w (f k)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => localComponent_singleIdele_of_ne (hv k) _

theorem part_prod (inj : Function.Injective fun j => (g j).w) (x : (Af K)ˣ) :
    part (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.pQ g) x = ∏ k, ui (g k).w (evU (g k).w x) := by
  refine idele_ext fun v => ?_
  by_cases h : ∃ j, (g j).w = v
  · obtain ⟨j, rfl⟩ := h
    rw [localComponent_prod_singleIdele inj (fun k => evU (g k).w x) j, evalUnits_part, if_pos ⟨j, rfl⟩]
  · rw [localComponent_prod_singleIdele_of_ne (fun k => evU (g k).w x) fun j => fun e => h ⟨j, e.symm⟩, evalUnits_part, if_neg]
    rintro ⟨j, e⟩
    exact h ⟨j, e⟩

variable {N : ℕ}

theorem mem_iwahoriLevel_iff_localPowerUnits {a : GA K N} : a ∈ iwQ p N g ↔ ∀ j, evG (g j).w a ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j) := by
  simp only [iwQ, Subgroup.mem_iInf, Subgroup.mem_comap]; rfl

variable (p g N) in
abbrev LocalIwahoriCosetsAt (j : ι) : Type := GL (Fin N) (LF g j) ⧸ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j)

def qsplit (x : GA K N ⧸ iwQ p N g) (j : ι) : LocalIwahoriCosetsAt p g N j := QuotientGroup.mk (evG (g j).w x.out)

theorem qsplit_mk (a : GA K N) (j : ι) : qsplit (a : GA K N ⧸ iwQ p N g) j = (evG (g j).w a : GL (Fin N) (LF g j)) := by
  obtain ⟨⟨b, hb⟩, e⟩ := QuotientGroup.mk_out_eq_mul (iwQ p N g) a
  rw [qsplit, e, map_mul]
  exact QuotientGroup.mk_mul_of_mem _ (mem_iwahoriLevel_iff_localPowerUnits.1 hb j)

theorem qsplit_injective : Function.Injective (qsplit (p := p) (N := N) (g := g)) := fun x y h => by
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq, mem_iwahoriLevel_iff_localPowerUnits]
  intro j
  rw [map_mul, map_inv]
  exact QuotientGroup.eq.1 (congrFun h j)

theorem qsplit_surjective (inj : Function.Injective fun j => (g j).w) : Function.Surjective (qsplit (p := p) (N := N) (g := g)) := fun y => by
  obtain ⟨a, ha, -⟩ := exists_puts inj fun j => (y j).out
  exact ⟨a, funext fun j => by rw [qsplit_mk, ha, QuotientGroup.out_eq']⟩

theorem qsplit_smul (a : GA K N) (x : GA K N ⧸ iwQ p N g) (j : ι) : qsplit (a • x) j = evG (g j).w a • qsplit x j := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk, qsplit_mk, qsplit_mk, smul_eq_mul, map_mul]; rfl

variable {R : Type} [CommRing R]

theorem hecke_hom_apply (J : Subgroup (GA K N)) (a : GA K N) (c : perm R J) : (hk N R J a).hom c = ArtinAllFields.Loc.hk R J J a c := by
  rw [hk, lin]
  have ex : ∃ φ : perm R J ⟶ perm R J, ⇑φ.hom = ⇑(ArtinAllFields.Loc.hk R J J a) :=
    ⟨Rep.ofHom ⟨ArtinAllFields.Loc.hk R J J a, fun x => LinearMap.ext fun f => ArtinAllFields.Loc.hecke_mapDomain_smul J J a x f⟩, rfl⟩
  rw [dif_pos ex]
  exact congrFun ex.choose_spec c

def tensorHeckeOperator (a : GA K N) : Module.End R ((∀ j, LocalIwahoriCosetsAt p g N j) →₀ R) := productTensorOperator fun j => ArtinAllFields.Loc.hk R _ _ (evG (g j).w a)

theorem mapDomain_qsplit_hecke_eq_tensorHecke (inj : Function.Injective fun j => (g j).w) (hU : ∀ j, ArtinAllFields.Loc.IsTame (LocalPowerUnitsAt p g j)) (a : GA K N)
    (c : GA K N ⧸ iwQ p N g →₀ R) :
    (ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) a c).mapDomain qsplit = tensorHeckeOperator a (c.mapDomain qsplit) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp only [map_add, Finsupp.mapDomain_add, h, h']
  | single x r =>
    rw [← Finsupp.smul_single_one x r, map_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, map_smul, Finsupp.mapDomain_single]
    congr 1
    ext z
    obtain ⟨y, rfl⟩ := qsplit_surjective inj z
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have fl : ∀ j (u : LocalIwahoriCosetsAt p g N j), (MulAction.orbit (ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j)) u).Finite := fun j u =>
      ArtinAllFields.Loc.finite_orbit (hU j) (ArtinAllFields.Loc.iwahori_le_maxCompact (hU j)) le_rfl u
    have fg : (MulAction.orbit (iwQ p N g) (a : GA K N ⧸ iwQ p N g)).Finite := by
      refine ((Set.Finite.pi fun j => fl j (qsplit (a : GA K N ⧸ iwQ p N g) j)).preimage qsplit_injective.injOn).subset ?_
      rintro _ ⟨⟨b, hb⟩, rfl⟩ j -
      exact ⟨⟨_, mem_iwahoriLevel_iff_localPowerUnits.1 hb j⟩, (qsplit_smul b (a : GA K N ⧸ iwQ p N g) j).symm⟩
    rw [Finsupp.mapDomain_apply_of_injective qsplit_injective, ArtinAllFields.Loc.hecke_single_one_apply fg, tensorHeckeOperator, productTensorOperator_single_apply]
    have el : ∀ j, ArtinAllFields.Loc.hk R _ _ (evG (g j).w a) (Finsupp.single (qsplit (x : GA K N ⧸ iwQ p N g) j) 1) (qsplit (y : GA K N ⧸ iwQ p N g) j) =
        if ∃ c ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j), ∃ d ∈ ArtinAllFields.Loc.iwahoriSubgroupWithDiagonal (Fin N) (LocalPowerUnitsAt p g j),
          (evG (g j).w x)⁻¹ * evG (g j).w y = c * evG (g j).w a * d then (1 : R) else 0 := fun j => by
      rw [qsplit_mk, qsplit_mk, ArtinAllFields.Loc.hecke_single_one_apply (fl j _)]
    simp only [el, Fintype.prod_boole]
    refine if_congr ⟨?_, fun h => ?_⟩ rfl rfl
    · rintro ⟨c, hc, d, hd, e⟩ j
      exact ⟨_, mem_iwahoriLevel_iff_localPowerUnits.1 hc j, _, mem_iwahoriLevel_iff_localPowerUnits.1 hd j, by rw [← map_inv, ← map_mul, ← map_mul, ← map_mul, e]⟩
    · choose c hc d hd e using h
      obtain ⟨c', hc', -⟩ := exists_puts inj c
      refine ⟨c', mem_iwahoriLevel_iff_localPowerUnits.2 fun j => hc' j ▸ hc j, (c' * a)⁻¹ * (x⁻¹ * y), mem_iwahoriLevel_iff_localPowerUnits.2 fun j => ?_, by group⟩
      simp only [map_mul, map_inv, hc', e, mul_assoc, inv_mul_cancel_left, mul_inv_rev]
      exact hd j

theorem mapDomain_qsplit_hecke_single_prime (inj : Function.Injective fun j => (g j).w) (hU : ∀ j, ArtinAllFields.Loc.IsTame (LocalPowerUnitsAt p g j)) (i : ι) (a : GL (Fin N) (LF g i))
    (x : GA K N ⧸ iwQ p N g) :
    (ArtinAllFields.Loc.hk R (iwQ p N g) (iwQ p N g) (HeckeOperators.put (g i).w a) (Finsupp.single x 1)).mapDomain qsplit =
      (ArtinAllFields.Loc.hk R _ _ a (Finsupp.single (qsplit x i) 1)).mapDomain (Function.update (qsplit x) i) := by
  rw [mapDomain_qsplit_hecke_eq_tensorHecke inj hU, Finsupp.mapDomain_single, tensorHeckeOperator, ← tensorOperator_update_single]
  congr 2
  funext j
  rcases eq_or_ne j i with rfl | n
  · rw [Function.update_self, HeckeOperators.evG_put_self]
  · rw [Function.update_of_ne n, HeckeOperators.evG_put_of_ne (inj.ne n)]
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    simp [ArtinAllFields.Loc.hecke_single_of_le_of_mem le_rfl (one_mem _)]

end ArtinAllFieldsProofs.PrincipalSeriesInjectivity
