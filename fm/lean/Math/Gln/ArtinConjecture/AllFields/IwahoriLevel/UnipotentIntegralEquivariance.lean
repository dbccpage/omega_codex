import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeValues
import Gln.ForMathlib.Compatibility.Lemmas
noncomputable section
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Loc.IwahoriSchwartzHecke
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ} {g n m : GL ι F} {J : Subgroup (GL ι F)}

def Meets (g : GL ι F) (x : GL ι F ⧸ J) : Prop := ∃ n ∈ unip ι F, ((g * n : GL ι F) : GL ι F ⧸ J) = x

theorem meets_self (g : GL ι F) : Meets g (g : GL ι F ⧸ J) := ⟨1, unip_one, by rw [mul_one]⟩

theorem meets_smul {h : GL ι F} {x : GL ι F ⧸ J} : Meets g (h • x) ↔ Meets (h⁻¹ * g) x := by
  refine exists_congr fun n => and_congr_right fun _ => ?_
  rw [← inv_smul_eq_iff, mul_assoc]; rfl

theorem meets_unip (hn : n ∈ unip ι F) {x : GL ι F ⧸ J} : Meets (g * n) x ↔ Meets g x :=
  ⟨fun ⟨_, h, e⟩ => ⟨_, unip_mul hn h, by rwa [← mul_assoc]⟩,
    fun ⟨_, h, e⟩ => ⟨_, unip_mul (unip_inv hn) h, by rwa [mul_assoc, mul_inv_cancel_left]⟩⟩

theorem meets_diag {t : ι → Fˣ} (ht : diag t ∈ J) {x : GL ι F ⧸ J} : Meets (g * diag t) x ↔ Meets g x :=
  ⟨fun ⟨_, h, e⟩ => ⟨_, unip_conj t h, (mk_eq.2 ⟨_, inv_mem ht, by group⟩).trans e⟩,
    fun ⟨_, h, e⟩ => ⟨_, unip_conj' t h, (mk_eq.2 ⟨_, ht, by group⟩).trans e⟩⟩

theorem integ_single (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) (c : Λ) (g : GL ι F) : integ Λ U (Finsupp.single x c) g = if Meets g x then c else 0 := by
  rw [integ, Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact if_congr Iff.rfl rfl rfl

theorem integ_apply (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) (g : GL ι F) : integ Λ U f g = ∑ᶠ x, if Meets g x then f x else 0 := by
  refine (lin_apply (LinearMap.proj g ∘ₗ integ Λ U) f).trans ?_
  simp [integ_single]

theorem integ_smul (x g : GL ι F) (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) : integ Λ U (f.mapDomain (x • ·)) g = integ Λ U f (x⁻¹ * g) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [Finsupp.mapDomain_add, h, h']
  | single y c => simp only [Finsupp.mapDomain_single, integ_single, meets_smul]

theorem integ_unip (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) (g : GL ι F) (hn : n ∈ unip ι F) : integ Λ U f (g * n) = integ Λ U f g := by
  simp only [integ_apply, meets_unip hn]

theorem integ_eq_single {f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ} {x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U} (hx : Meets g x) (h : ∀ y, Meets g y → f y ≠ 0 → y = x) :
    integ Λ U f g = f x := by
  rw [integ_apply, finsum_eq_single _ x, if_pos hx]
  exact fun y hy => ite_eq_right_iff.2 fun k => by_contra fun k' => hy (h y k k')

theorem integ_eq_zero {f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ} (h : ∀ y, Meets g y → f y = 0) : integ Λ U f g = 0 := by
  rw [integ_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun y => ite_eq_right_iff.2 (h y)

theorem integ_pull (hU : IsTame U) (h : iwahoriSubgroupWithDiagonal ι U ≤ J) (hJ : J ≤ maxCompact ι F) (x : GL ι F ⧸ J) (g : GL ι F) :
    integ Λ U (hk Λ J (iwahoriSubgroupWithDiagonal ι U) 1 (Finsupp.single x 1)) g = if Meets g x then 1 else 0 := by
  have key : ∀ y : GL ι F, hk Λ J (iwahoriSubgroupWithDiagonal ι U) 1 (Finsupp.single x 1) y = if (y : GL ι F ⧸ J) = x then 1 else 0 := fun y => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    rw [hecke_single_apply₂ (finite_orbit hU hJ le_rfl _)]
    refine if_congr (Iff.trans ?_ mk_eq.symm) rfl rfl
    exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨_, mul_mem ha (h hb), by simpa using e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, 1, one_mem _, by simpa using e⟩⟩
  split_ifs with k
  · obtain ⟨n, hn, rfl⟩ := k
    rw [integ_eq_single ⟨n, hn, rfl⟩, key, if_pos rfl]
    rintro _ ⟨n', hn', rfl⟩ k
    rw [key] at k
    have k := hJ (QuotientGroup.eq.1 (ite_ne_right_iff.1 k).1)
    refine QuotientGroup.eq.2 (unipotent_mem_iwahori ?_ fun i j _ => (mem_maxCompact.1 k i j).1)
    simpa [mul_assoc] using unip_mul (unip_inv hn') hn
  · refine integ_eq_zero ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [key, if_neg fun e => k ⟨n, hn, e⟩]

theorem meets_one (hU : IsTame U) (hm : m ∈ monomials ι F) :
    Meets m ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) ↔ ∃ t : ι → Fˣ, (∀ i, t i ∈ U) ∧ m = diag t := by
  constructor
  · rintro ⟨n, hn, e⟩
    obtain ⟨b, hb, e⟩ := mk_eq.1 e
    simpa using monomial_unique (m := 1) hU hb (.inr hn) ⟨1, 1, by simp⟩ hm (by simp [e])
  · rintro ⟨t, ht, rfl⟩
    simpa using (meets_diag (diag_mem_iwahori_of_isTame hU ht)).2 (meets_self 1)

theorem integ_tor_base (hU : IsDeep Λ U) (t : ι → Fˣ) (hm : m ∈ monomials ι F) :
    integ Λ U (tor Λ U t (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1)) m =
      integ Λ U (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1) (m * (diag t)⁻¹) := by
  have hT := hU.toIsTame
  obtain ⟨r, w, rfl⟩ := hm
  rw [integ_apply, finsum_eq_apartment hU (.inl rfl), finsum_mem_def, finsum_eq_single _ ((diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U),
    Set.indicator_of_mem (Set.mem_image_of_mem _ (show diag t ∈ monomials ι F from ⟨t, 1, by simp⟩)), integ_single]
  · refine if_congr ?_ ?_ rfl
    · have e : ((diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = diag t • ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) := by simp
      rw [e, meets_smul, meets_one hT ⟨t⁻¹ * r, w, by simp [mul_assoc]⟩,
        meets_one hT ⟨r * t⁻¹ ∘ w.symm, w, by rw [← map_inv, mul_assoc, perm_mul_diag, map_mul, mul_assoc]⟩]
      refine exists_congr fun s => and_congr_right fun _ => ?_
      rw [inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul, mul_comm t]
    · rw [tor, hecke_single_apply₂ (fin hT hT _), if_pos ⟨1, one_mem _, 1, one_mem _, by simp⟩]
  · intro y hy
    rw [Set.indicator_apply_eq_zero]
    rintro ⟨m, hm, rfl⟩
    refine ite_eq_right_iff.2 fun _ => ?_
    rw [tor, hecke_single_apply₂ (fin hT hT _), if_neg]
    rintro ⟨a, ha, b, hb, e⟩
    obtain ⟨s, hs, e'⟩ := monomial_unique (m := diag t) hT ha (.inl (inv_mem hb)) ⟨t, 1, by simp⟩ hm (by rw [e]; group)
    exact hy (mk_eq.2 ⟨_, diag_mem_iwahori_of_isTame hT hs, e'⟩)
  · exact (Finset.finite_toSet _).subset fun y hy => Finsupp.mem_support_iff.2 (ite_ne_right_iff.1 hy).2
  · intro s hs y
    refine if_congr ?_ ?_ rfl
    · rw [meets_smul, ← map_inv, ← mul_assoc, ← map_mul, mul_comm s⁻¹, map_mul, mul_assoc, diag_mul_perm s⁻¹, ← mul_assoc]
      exact meets_diag (diag_mem_iwahori_of_isTame hT fun i => U.inv_mem (hs _))
    · have e : diag s • ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) :=
        mk_eq.2 ⟨_, diag_mem_iwahori_of_isTame hT hs, by simp⟩
      have := hecke_mapDomain_smul (Λ := Λ) (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι U) (diag t) (diag s) (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1)
      rw [Finsupp.mapDomain_single, e] at this
      exact (DFunLike.congr_fun this _).trans (Finsupp.mapDomain_apply_of_injective (MulAction.injective (diag s)) _ y)

theorem integ_tor (hU : IsDeep Λ U) (t : ι → Fˣ) (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) (g : GL ι F) :
    integ Λ U (tor Λ U t f) g = integ Λ U f (g * (diag t)⁻¹) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [h, h']
  | single x c =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, Pi.smul_apply]
    congr 1
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨a, ha, m, hm, n, hn, e⟩ := iwasawa hU.toIsTame (x⁻¹ * g)
    obtain rfl := inv_mul_eq_iff_eq_mul.1 e
    have : Finsupp.single (x : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) (1 : Λ) =
        (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1).mapDomain ((x * a) • ·) := by
      rw [Finsupp.mapDomain_single]; congr 1
      exact (mk_eq.2 ⟨a, ha, by simp⟩).symm
    rw [this, tor, hecke_mapDomain_smul, integ_smul, integ_smul, show (x * a)⁻¹ * (x * (a * m * n)) = m * n by group,
      show (x * a)⁻¹ * (x * (a * m * n) * (diag t)⁻¹) = m * (diag t)⁻¹ * (diag t * n * (diag t)⁻¹) by group,
      integ_unip _ _ hn, integ_unip _ _ (unip_conj t hn)]
    exact integ_tor_base hU t hm
end ArtinAllFields.Loc.IwahoriSchwartzHecke
