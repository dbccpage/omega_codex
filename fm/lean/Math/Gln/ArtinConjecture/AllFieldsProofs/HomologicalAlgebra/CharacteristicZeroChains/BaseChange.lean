import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Pointwise DirectSum
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainBaseChange
open ArtinAllFields.Cx ArtinAllFields.Ch ArtinAllFields.Cx.HeckeOperators ArtinAllFields.Cx.Lc ArtinAllFieldsProofs.EfAuto

section cind
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {J : Subgroup (GA K N)}
  {R : Type} [CommRing R] {W : Rep.{0} R J} {v : Pl K}

theorem part_compl' (a : GA K N) : part T (part Tᶜ a) = 1 := by
  rw [part_part, Set.inter_compl_self, part_empty]

theorem part_compl_compl (a : GA K N) : part Tᶜ (part Tᶜ a) = part Tᶜ a := by
  rw [part_part, Set.inter_self]

theorem part_self (a : GA K N) : part T (part T a) = part T a := by
  rw [part_part, Set.inter_self]

theorem part_compl_part (a : GA K N) : part Tᶜ (part T a) = 1 := by
  rw [part_part, Set.compl_inter_self, part_empty]

theorem mul_parts (a : GA K N) : part T a * part Tᶜ a = a := ArtinAllFields.Top.PrincipalSeries₂.part_mul_compl T a

theorem inv_one {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) {u : GA K N} (h1 : part T u = 1)
    (h2 : part Tᶜ u ∈ cong p K N) (g : GA K N) : f (g * u) = f g := by
  have m : ((u, (1 : J), (1 : R)) : GA K N × J × R) ∈ compactIndRelations p K N T J R := ⟨by simpa using h1, h2, rfl⟩
  simpa using hf.1 _ m g

theorem put_mem_cong_of_not_wild (hvw : v ∉ wild p K) {u} (m : u ∈ (completionValuationRing v).K N) : put v u ∈ cong p K N := by
  have h := part_mem_cong_of_tame (p := p) (T := {v}) (a := put v u) (fun w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hvw)
    (mem_one.2 fun w => by rcases eq_or_ne w v with rfl | n <;> simp [*, one_mem])
  rwa [part_singleAt₂, if_pos (Set.mem_singleton v)] at h

theorem sph (hvT : v ∉ T) (hvw : v ∉ wild p K) {f} (hf : f ∈ compactIndMaximalTame p K N T J W) : Sph v f := fun u m a =>
  inv_one hf (by rw [part_singleAt₂, if_neg hvT]) (by rw [part_singleAt₂, if_pos (show v ∈ Tᶜ from hvT)]; exact put_mem_cong_of_not_wild hvw m) a

theorem heckeP_mem (hvT : v ∉ T) (hvw : v ∉ wild p K) (i : ℕ) {f} (hf : f ∈ compactIndMaximalTame p K N T J W) :
    heckeP v i f ∈ compactIndMaximalTame p K N T J W := by
  have hs := sph hvT hvw hf
  rw [hs.heckeP R]
  have hU : IsMax v ((cong p K N).map (part Tᶜ)) := isMax (S := Tᶜ) hvT hvw
  have hfU : ∀ u ∈ (cong p K N).map (part Tᶜ), ∀ a, f (a * u) = f a := by
    rintro _ ⟨c, hc, rfl⟩ a
    exact inv_one hf (part_compl' c) (by rw [part_compl_compl]; exact part_mem_cong _ hc) a
  have hc (b : GA K N) : evG v (part T b) = 1 := by rw [evalGL_part, if_neg hvT]
  refine ⟨fun b hb g => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hb
    rw [h3, one_smul, hp_apply, hp_apply, map_smul, map_sum]
    congr 1
    have e : g * b.1 = g * part T b.1 * part Tᶜ b.1 := by rw [mul_assoc, mul_parts]
    rw [e, ← map_sum, hU.sum_left hfU ⟨part Tᶜ b.1, h2, part_compl_compl _⟩, map_sum]
    refine Finset.sum_congr rfl fun Z _ => ?_
    have m : ((part T b.1, b.2.1, (1 : R)) : GA K N × J × R) ∈ compactIndRelations p K N T J R :=
      ⟨by rw [part_self, h1], by rw [part_compl_part]; exact one_mem _, rfl⟩
    have := hf.1 _ m (g * put v (Dvr.rep Z))
    simp only [one_smul] at this
    rw [mul_assoc g, mul_singleAt_comm (hc b.1), ← mul_assoc, this]
  · obtain ⟨C, hC, hs0⟩ := hf.2
    refine ⟨⋃ Z ∈ gr (completionValuationRing v).k N i, (C * (ArtinAllFields.Top.PrincipalSeries₂.MaximalCompactSubgroup N K : Set (GA K N))) * {(put v (Dvr.rep Z))⁻¹},
      Finset.isCompact_biUnion _ fun Z _ => (hC.mul ArtinAllFields.Top.PrincipalSeries₂.isCompact_maximalCompactSubgroup).mul isCompact_singleton, fun g hg => ?_⟩
    rw [hp_apply, Finset.sum_eq_zero fun Z hZ => ?_, smul_zero]
    refine hs0 _ fun b hb hm => ?_
    obtain ⟨h1, h2, h3⟩ := hb
    have m : ((part T b.1, b.2.1, (1 : R)) : GA K N × J × R) ∈ compactIndRelations p K N T J R :=
      ⟨by rw [part_self, h1], by rw [part_compl_part]; exact one_mem _, rfl⟩
    refine hg _ m (Set.mem_biUnion hZ (Set.mem_mul.2 ⟨g * put v (Dvr.rep Z) * b.1 * (part Tᶜ b.1)⁻¹,
      Set.mem_mul.2 ⟨_, hm, _, ArtinAllFields.Top.PrincipalSeries₂.cong_le p (inv_mem h2), rfl⟩, _, rfl, ?_⟩))
    have e : b.1 * (part Tᶜ b.1)⁻¹ = part T b.1 := by
      rw [mul_inv_eq_iff_eq_mul]; exact (mul_parts b.1).symm
    have c := mul_singleAt_comm (hc b.1) (Dvr.rep Z)
    calc g * put v (Dvr.rep Z) * b.1 * (part Tᶜ b.1)⁻¹ * (put v (Dvr.rep Z))⁻¹
        = g * (put v (Dvr.rep Z) * (b.1 * (part Tᶜ b.1)⁻¹)) * (put v (Dvr.rep Z))⁻¹ := by group
      _ = g * part T b.1 := by rw [e, ← c]; group

theorem left_mem {f} (hf : f ∈ compactIndMaximalTame p K N T J W) (g : GA K N) : (fun a => f (g * a)) ∈ compactIndMaximalTame p K N T J W := by
  obtain ⟨h, C, hC, s⟩ := hf
  exact ⟨fun b hb x => by simpa only [mul_assoc] using h b hb (g * x), _, (Homeomorph.mulLeft g).isCompact_preimage.2 hC,
    fun x n => s _ fun b hb m => n b hb (by show g * (x * b.1) ∈ C; rwa [← mul_assoc])⟩

variable (X : Side p K)

theorem valid : (CompactIndSystem X N T J W).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp
  ρ_mul _ _ _ := by ext; simp [mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h a m := h a fun F sh => m F fun v k => sh v (le k)
  sub_act _ _ _ h := left_mem h _
  null_act _ _ _ h _ m := h _ (BorelIwasawa.inv_mul_mem_support_of_smul X m)

theorem isMap_hecke (hvT : v ∉ T) (hvw : v ∉ wild p K) (i : ℕ) :
    (CompactIndSystem X N T J W).IsMap (CompactIndSystem X N T J W) id id (heckeP v i) :=
  ⟨fun _ _ => rfl, fun _ _ => heckeP_lin _, fun _ _ _ f _ => heckeP_left _ f, fun _ _ _ h => heckeP_mem hvT hvw i h,
    fun s _ _ h k => s.map_id.symm ▸ (sph hvT hvw h).vanish X hvT (fun _ h => h.elim) k⟩

theorem isHom_hecke (hvT : v ∉ T) (hvw : v ∉ wild p K) (i : ℕ) :
    IsHom 0 (ArtinAllFields.Cx.hecke v i (CompactIndSystem X N T J W)) :=
  (isMap_hecke X hvT hvw i).isHom (valid X) (valid X)

end cind
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy in
theorem tame {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev) (i : FixedTameHeckeIndex S) :
    Sh.FieldType₂.under 𝔫.fld i.1.1 ∉ ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫) := by
  intro h
  have h1 : ArtinSoluble.Place.ofQ p i.1.1 ∉ S := fun m => i.1.2 ((ArtinAllFields.Fld.Lev.mem_primes S).2 (by
    rw [← ArtinAllFields.Fld.mover_smul]; exact S.isLevel.stable _ (ArtinAllFields.Fld.mover_mem _ _) _ m))
  have h2 : ArtinSoluble.Place.ofQ p i.1.1 ∉ ArtinSoluble.pPlaces p := fun m => h1 (S.isLevel.pPlaces_subset m)
  have h3 : i.1.1.char ≠ p := fun e => h2 (by
    show (ArtinSoluble.Place.ofSeq p fun _ => i.1.1).char = _
    rw [ArtinSoluble.Place.char_ofSeq, e]; rfl)
  apply h3
  change ((p : NumberField.RingOfIntegers 𝔫.fld)) ∈ i.1.1.ideal.under (NumberField.RingOfIntegers 𝔫.fld) at h
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at h
  have z : ((p : ArtinSoluble.AlgebraicIntegers₃ ⧸ i.1.1.ideal)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk i.1.1.ideal)]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
  exact CharP.ringChar_of_prime_eq_zero Fact.out z
section basis
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {J : Subgroup (GA K N)}

variable (p T J) in
def H : Subgroup (GA K N) := J.comap (part T) ⊓ (cong p K N).comap (part Tᶜ)

theorem mem_H_of {R : Type} [CommRing R] {b : GA K N × J × R} (hb : b ∈ compactIndRelations p K N T J R) : b.1 ∈ H p T J :=
  Subgroup.mem_inf.2 ⟨by show part T b.1 ∈ J; rw [hb.1]; exact b.2.1.2, hb.2.1⟩

def jOf (h : H p T J) : J := ⟨part T h.1, (Subgroup.mem_inf.1 h.2).1⟩

theorem rel_of (R : Type) [CommRing R] (h : H p T J) : ((h.1, jOf h, (1 : R)) : GA K N × J × R) ∈ compactIndRelations p K N T J R :=
  ⟨rfl, (Subgroup.mem_inf.1 h.2).2, rfl⟩

theorem jOf_mul (h h' : H p T J) : jOf (h * h') = jOf h * jOf h' := Subtype.ext (map_mul (part T) h.1 h'.1)

def hOf (g : GA K N) : H p T J := ⟨(QuotientGroup.mk (s := H p T J) g).out⁻¹ * g, by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (H p T J) g
  rw [e, mul_inv_rev, inv_mul_cancel_right]; exact inv_mem u.2⟩

theorem out_mul_hOf (g : GA K N) : (QuotientGroup.mk (s := H p T J) g).out * (hOf g : H p T J).1 = g := by
  simp [hOf]

theorem rho_inv_rho {R : Type} [CommRing R] {W : Rep.{0} R J} (j : J) (x : W) : W.ρ j⁻¹ (W.ρ j x) = x := by
  simp

theorem apply_mul {R : Type} [CommRing R] {W : Rep.{0} R J} {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W)
    (g : GA K N) (h : H p T J) : f (g * h.1) = W.ρ (jOf h)⁻¹ (f g) := by
  have := hf.1 _ (rel_of R h) g
  simp only [one_smul] at this
  rw [← this, rho_inv_rho]

variable {R : Type} [CommRing R] {W : Rep.{0} R J}

def fn (z : GA K N ⧸ H p T J →₀ W) (g : GA K N) : W :=
  W.ρ (jOf (hOf g : H p T J))⁻¹ (z (QuotientGroup.mk g))

theorem hOf_mul (g : GA K N) (h : H p T J) : (hOf (g * h.1) : H p T J) = hOf g * h := by
  apply Subtype.ext
  simp [hOf, QuotientGroup.mk_mul_of_mem g h.2, mul_assoc]

theorem hOf_out (q : GA K N ⧸ H p T J) : (hOf q.out : H p T J) = 1 := by
  apply Subtype.ext; simp [hOf]

theorem fn_mem (z : GA K N ⧸ H p T J →₀ W) : fn z ∈ compactIndMaximalTame p K N T J W := by
  refine ⟨fun b hb g => ?_, ((z.support.image fun q => q.out : Finset (GA K N)) : Set (GA K N)),
    (Finset.finite_toSet _).isCompact, fun g hg => ?_⟩
  · let h : H p T J := ⟨b.1, mem_H_of hb⟩
    have e1 : jOf h = b.2.1 := Subtype.ext hb.1
    rw [hb.2.2, one_smul, fn, fn, show b.1 = h.1 from rfl, hOf_mul, jOf_mul, e1, QuotientGroup.mk_mul_of_mem g h.2,
      mul_inv_rev, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (W.ρ b.2.1), ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply]
  · by_cases n : z (QuotientGroup.mk g) = 0
    · rw [fn, n, map_zero]
    · exfalso
      have m := rel_of R ((hOf g : H p T J)⁻¹)
      refine hg _ m ?_
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finsupp.mem_support_iff]
      refine ⟨QuotientGroup.mk g, n, ?_⟩
      show _ = g * ((hOf g : H p T J)⁻¹ : H p T J).1
      rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq]
      exact out_mul_hOf g

theorem isOpen_H (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) : IsOpen (H p T J : Set (GA K N)) := by
  rw [H, Subgroup.coe_inf, Subgroup.coe_comap, Subgroup.coe_comap]
  exact hJ.isOpen.inter (isLv_congruence_group.isOpen.preimage ArtinAllFields.Top.PrincipalSeries₂.continuous_part)

theorem finite_supp (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) :
    (Function.support fun q : GA K N ⧸ H p T J => f q.out).Finite := by
  obtain ⟨C, hC, s⟩ := hf.2
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun c : C => c.1 • (H p T J : Set (GA K N)))
    (fun c => (isOpen_H hJ).smul c.1) (fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, Set.mem_smul_set.2 ⟨1, one_mem _, mul_one c⟩⟩)
  refine (t.finite_toSet.image fun c => (QuotientGroup.mk c.1 : GA K N ⧸ H p T J)).subset fun q hq => ?_
  by_contra n
  apply hq
  refine s _ fun b hb m => n ?_
  obtain ⟨c, hct, hc⟩ := Set.mem_iUnion₂.1 (ht m)
  obtain ⟨y, hy, e⟩ := Set.mem_smul_set.1 hc
  refine ⟨c, hct, ?_⟩
  have e' : q.out = c.1 * (y * b.1⁻¹) := by
    rw [← mul_assoc, show c.1 * y = q.out * b.1 from e]; group
  rw [← QuotientGroup.out_eq' q, e', QuotientGroup.mk_mul_of_mem _ (mul_mem hy (inv_mem (mem_H_of hb)))]

variable (W) in
def compactIndDirectSumEquiv (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) : compactIndMaximalTame p K N T J W ≃ₗ[R] (GA K N ⧸ H p T J →₀ W) where
  toFun f := Finsupp.ofSupportFinite (fun q => f.1 q.out) (finite_supp hJ f.2)
  map_add' f f' := Finsupp.ext fun q => by simp [Finsupp.ofSupportFinite_coe]
  map_smul' r f := Finsupp.ext fun q => by simp [Finsupp.ofSupportFinite_coe]
  invFun z := ⟨fn z, fn_mem z⟩
  left_inv f := Subtype.ext (funext fun g => by
    simp only [fn, Finsupp.ofSupportFinite_coe]
    rw [← apply_mul f.2, out_mul_hOf])
  right_inv z := Finsupp.ext fun q => by
    have e : jOf (hOf q.out : H p T J) = 1 := by rw [hOf_out]; exact Subtype.ext (map_one (part T))
    simp [Finsupp.ofSupportFinite_coe, fn, e]

theorem compactIndDirectSumEquiv_symm_apply (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (z : GA K N ⧸ H p T J →₀ W) : ((compactIndDirectSumEquiv W hJ).symm z).1 = fn z := rfl

end basis
theorem dfinsupp_basis_apply {ι R : Type} [CommRing R] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    {η : ι → Type} (b : ∀ i, Module.Basis (η i) R (M i)) (x : (i : ι) × η i) :
    DFinsupp.basis b x = DFinsupp.single x.1 (b x.1 x.2) := by
  obtain ⟨i, z⟩ := x
  rw [Module.Basis.apply_eq_iff]
  ext ⟨j, y⟩
  simp [DFinsupp.basis, Finsupp.single_apply, DFinsupp.single_apply]
  by_cases h : i = j
  · subst h; simp [Finsupp.single_apply]
  · simp [h]

section chains
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K) {T : Set (Pl K)}
  {J : Subgroup (GA K N)}

theorem alive_empty_eq_univ_or_empty (s : List (SubspaceFlagVertex K N)) :
    X.alive (∅ : Set (Pos K)) s = Set.univ ∨ X.alive (∅ : Set (Pos K)) s = ∅ := by
  by_cases h : X.alive (∅ : Set (Pos K)) s = Set.univ
  · exact Or.inl h
  · right
    obtain ⟨a, ha⟩ : ∃ a, a ∉ X.alive (∅ : Set (Pos K)) s := by
      by_contra! h'; exact h (Set.eq_univ_of_forall h')
    refine Set.eq_empty_of_forall_notMem fun b hb => ha fun F sh => ?_
    rcases hb F sh with e | e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact absurd e (Set.notMem_empty _)

variable {R : Type} [CommRing R] {W : Rep.{0} R J}

theorem comap_bot {s : List (SubspaceFlagVertex K N)} (hs : X.alive (∅ : Set (Pos K)) s = Set.univ) :
    ((CompactIndSystem X N T J W).null s).comap ((CompactIndSystem X N T J W).sub s).subtype = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro ⟨f, hf⟩ m
  exact Subtype.ext (funext fun a => mem_vanish.1 (show f ∈ vanish R W (X.alive (∅ : Set (Pos K)) s) from m) a
    (hs ▸ Set.mem_univ a))

theorem comap_top {s : List (SubspaceFlagVertex K N)} (hs : X.alive (∅ : Set (Pos K)) s = ∅) :
    ((CompactIndSystem X N T J W).null s).comap ((CompactIndSystem X N T J W).sub s).subtype = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨f, hf⟩ -
  exact mem_vanish.2 fun a m => by rw [hs] at m; exact absurd m (Set.notMem_empty _)

variable (T J) in
abbrev Idx (ι : Type) (s : List (SubspaceFlagVertex K N)) : Type :=
  {x : (_ : GA K N ⧸ H p T J) × ι // X.alive (∅ : Set (Pos K)) s = Set.univ}

def stalkBasis (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {ι : Type} (bW : Module.Basis ι R W) (s : List (SubspaceFlagVertex K N)) :
    Module.Basis (Idx X T J ι s) R ((CompactIndSystem X N T J W).Stalk s) :=
  if hs : X.alive (∅ : Set (Pos K)) s = Set.univ then
    (((Finsupp.basis fun _ : GA K N ⧸ H p T J => bW).map (compactIndDirectSumEquiv W hJ).symm).map
      (Submodule.quotEquivOfEqBot _ (comap_bot X hs)).symm).reindex (Equiv.subtypeUnivEquiv fun _ => hs).symm
  else
    haveI : IsEmpty (Idx X T J ι s) := ⟨fun x => hs x.2⟩
    haveI : Subsingleton ((CompactIndSystem X N T J W).Stalk s) := ⟨fun x y => by
      induction x using Submodule.Quotient.induction_on
      induction y using Submodule.Quotient.induction_on
      exact (Submodule.Quotient.eq _).2 (by rw [comap_top X ((alive_empty_eq_univ_or_empty X s).resolve_left hs)]; exact Submodule.mem_top)⟩
    Module.Basis.empty _

theorem stalkBasis_apply (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {ι : Type} (bW : Module.Basis ι R W) {s : List (SubspaceFlagVertex K N)}
    (x : Idx X T J ι s) :
    stalkBasis X hJ bW s x = Submodule.Quotient.mk ⟨fn (Finsupp.single x.1.1 (bW x.1.2)), fn_mem _⟩ := by
  rw [stalkBasis, dif_pos x.2, Module.Basis.reindex_apply]
  erw [Module.Basis.map_apply, Module.Basis.map_apply, Submodule.quotEquivOfEqBot_symm_apply]
  simp only [Equiv.symm_symm, Finsupp.coe_basis]
  rfl

variable (K N) in
def reps : Set (List (SubspaceFlagVertex K N)) := Classical.epsilon fun U : Set (List (SubspaceFlagVertex K N)) =>
  [] ∉ U ∧ ∀ s : List (SubspaceFlagVertex K N), s ≠ [] → ∃! γ : GeneralLinearOver K N, List.map (fun x => γ • x) s ∈ U

theorem reps_spec (X : Side p K) (T : Set (Pl K)) {R : Type} [CommRing R] {J : Subgroup (GA K N)} (W : Rep.{0} R J) :
    [] ∉ reps N K ∧ ∀ s : List (SubspaceFlagVertex K N), s ≠ [] → ∃! γ : GeneralLinearOver K N, List.map (fun x => γ • x) s ∈ reps N K :=
  Classical.epsilon_spec (p := fun U : Set (List (SubspaceFlagVertex K N)) =>
    [] ∉ U ∧ ∀ s : List (SubspaceFlagVertex K N), s ≠ [] → ∃! γ : GeneralLinearOver K N, List.map (fun x => γ • x) s ∈ U)
    ((valid X (T := T) (J := J) (W := W)).exists_reps)

variable (W) in
def chainsStalkEquiv : (⨁ s : reps N K, (CompactIndSystem X N T J W).Stalk s) ≃ₗ[R] (CompactIndSystem X N T J W).Ch :=
  Classical.choose ((valid X (T := T) (J := J) (W := W)).exists_equiv (reps N K) (reps_spec X T W).1 (reps_spec X T W).2)

variable (W) in
theorem chainsStalkEquiv_spec (s : reps N K) (a : (CompactIndSystem X N T J W).sub s) :
    chainsStalkEquiv X W (DirectSum.of (fun s : reps N K => (CompactIndSystem X N T J W).Stalk s) s (Submodule.Quotient.mk a)) =
      (CompactIndSystem X N T J W).of s a :=
  Classical.choose_spec ((valid X (T := T) (J := J) (W := W)).exists_equiv (reps N K) (reps_spec X T W).1
    (reps_spec X T W).2) s a

def chainsBasis (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {ι : Type} (bW : Module.Basis ι R W) :
    Module.Basis ((s : reps N K) × Idx X T J ι s) R (CompactIndSystem X N T J W).Ch :=
  (DFinsupp.basis fun s : reps N K => stalkBasis X hJ bW s.1).map (chainsStalkEquiv X W)

theorem chainsBasis_apply (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {ι : Type} (bW : Module.Basis ι R W) (x : (s : reps N K) × Idx X T J ι s) :
    chainsBasis X hJ bW x = (CompactIndSystem X N T J W).of x.1 (fn (Finsupp.single x.2.1.1 (bW x.2.1.2))) := by
  rw [chainsBasis, Module.Basis.map_apply, dfinsupp_basis_apply, stalkBasis_apply]
  have := chainsStalkEquiv_spec (T := T) X W x.1 ⟨fn (Finsupp.single x.2.1.1 (bW x.2.1.2)), fn_mem _⟩
  convert this using 2
  · rfl
  · simp only [DirectSum.of]; erw [DFinsupp.singleAddHom_apply]; congr
    all_goals exact Subsingleton.elim _ _

variable {R' : Type} [CommRing R'] {φ : R →+* R'} {W' : Rep.{0} R' J}

theorem comp_mem (w : ArtinAllFields.EF.Sh.Semi φ W W') {f : GA K N → W} (hf : f ∈ compactIndMaximalTame p K N T J W) :
    (w.f ∘ f) ∈ compactIndMaximalTame p K N T J W' := by
  obtain ⟨h, C, hC, s⟩ := hf
  refine ⟨fun b hb g => ?_, C, hC, fun g hg => ?_⟩
  · have m : ((b.1, b.2.1, (1 : R)) : GA K N × J × R) ∈ compactIndRelations p K N T J R := ⟨hb.1, hb.2.1, rfl⟩
    have := h _ m g
    simp only [one_smul] at this
    simp only [Function.comp_apply]
    rw [hb.2.2, one_smul, ← w.eqv, this]
  · simp only [Function.comp_apply]
    rw [s g fun b hb => hg (b.1, b.2.1, 1) ⟨hb.1, hb.2.1, rfl⟩, map_zero]

theorem comp_fn (w : ArtinAllFields.EF.Sh.Semi φ W W') (z : GA K N ⧸ H p T J →₀ W) :
    w.f ∘ fn z = fn (z.mapRange w.f (map_zero _)) := funext fun g => by
  simp [fn, w.eqv]

theorem exists_eta (w : ArtinAllFields.EF.Sh.Semi φ W W') : ∃ F : (CompactIndSystem X N T J W).Ch →ₛₗ[φ] (CompactIndSystem X N T J W').Ch,
    ∀ s, ∀ f ∈ (CompactIndSystem X N T J W).sub s, F ((CompactIndSystem X N T J W).of s f) = (CompactIndSystem X N T J W').of s (w.f ∘ f) :=
  BorelIwasawa.exists_change w.f rfl (fun _ _ => rfl) (fun _ f hf => comp_mem w hf)
    (fun s f hf => mem_vanish.2 fun a m => by simp [mem_vanish.1 hf a m])

theorem isBC (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (w : ArtinAllFields.EF.Sh.Semi φ W W') (hw : ArtinAllFields.EF.Sh.IsBC w.f)
    (F : (CompactIndSystem X N T J W).Ch →ₛₗ[φ] (CompactIndSystem X N T J W').Ch)
    (hF : ∀ s, ∀ f ∈ (CompactIndSystem X N T J W).sub s, F ((CompactIndSystem X N T J W).of s f) = (CompactIndSystem X N T J W').of s (w.f ∘ f)) :
    ArtinAllFields.EF.Sh.IsBC F := by
  obtain ⟨ι, b, b', e⟩ := hw
  refine ⟨_, chainsBasis X hJ b, chainsBasis X hJ b', fun x => ?_⟩
  rw [chainsBasis_apply, chainsBasis_apply, hF _ _ (fn_mem _), comp_fn, Finsupp.mapRange_single, e]

theorem deg_eta (F : (CompactIndSystem X N T J W).Ch →ₛₗ[φ] (CompactIndSystem X N T J W').Ch) (w : ArtinAllFields.EF.Sh.Semi φ W W')
    (hF : ∀ s, ∀ f ∈ (CompactIndSystem X N T J W).sub s, F ((CompactIndSystem X N T J W).of s f) = (CompactIndSystem X N T J W').of s (w.f ∘ f))
    (n : ℤ) : ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := (CompactIndSystem X N T J W).Ch) n, F z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := (CompactIndSystem X N T J W').Ch) n :=
  fun _ hz => Sys.mem_of_deg F (fun s a ha hl => by rw [hF s a ha]; exact Sys.of_mem hl) hz

theorem d_eta (F : (CompactIndSystem X N T J W).Ch →ₛₗ[φ] (CompactIndSystem X N T J W').Ch) (w : ArtinAllFields.EF.Sh.Semi φ W W')
    (hF : ∀ s, ∀ f ∈ (CompactIndSystem X N T J W).sub s, F ((CompactIndSystem X N T J W).of s f) = (CompactIndSystem X N T J W').of s (w.f ∘ f))
    (z : (CompactIndSystem X N T J W).Ch) : F (ArtinAllFields.Ch.d z) = ArtinAllFields.Ch.d (F z) := by
  induction z using Sys.Ch.ind with
  | of s a ha =>
    rw [(valid X).d_of ha, ArtinSoluble.Z.K.map_cob, hF s a ha, (valid X).d_of (comp_mem w ha)]
    exact congrArg (fun c => ArtinSoluble.Z.K.cob c s) (funext fun t => hF t a ha)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem hecke_eta {v : Pl K} (hvT : v ∉ T) (hvw : v ∉ wild p K) (i : ℕ)
    (F : (CompactIndSystem X N T J W).Ch →ₛₗ[φ] (CompactIndSystem X N T J W').Ch) (w : ArtinAllFields.EF.Sh.Semi φ W W')
    (hF : ∀ s, ∀ f ∈ (CompactIndSystem X N T J W).sub s, F ((CompactIndSystem X N T J W).of s f) = (CompactIndSystem X N T J W').of s (w.f ∘ f))
    (z : (CompactIndSystem X N T J W).Ch) :
    F (ArtinAllFields.Cx.hecke v i (CompactIndSystem X N T J W) z) = ArtinAllFields.Cx.hecke v i (CompactIndSystem X N T J W') (F z) := by
  induction z using Sys.Ch.ind with
  | of s a ha =>
    simp only [ArtinAllFields.Cx.hecke]
    rw [(isMap_hecke X hvT hvw i).map_of ha, hF _ _ (heckeP_mem hvT hvw i ha), hF s a ha,
      (isMap_hecke X hvT hvw i).map_of (comp_mem w ha), List.map_id]
    congr 1
    rw [(sph hvT hvw ha).heckeP R, (sph hvT hvw (comp_mem w ha)).heckeP R']
    funext g
    simp [hp_apply, map_sum]
  | add x y hx hy => simp only [map_add, hx, hy]

end chains

open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy in
theorem chainsFreeAndBaseChange_holds : ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainsFreeAndBaseChange := by
  intro p _ D 𝔫 S R R' _ _ φ J hJ W W' w hw _ _
  have hv (i : FixedTameHeckeIndex S) : Sh.FieldType₂.under 𝔫.fld i.1.1 ∉ ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫) := tame 𝔫 S i
  obtain ⟨F, hF⟩ := exists_eta 𝔫.X (N := D.N) (T := ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) (J := J) w
  obtain ⟨ι, b, b', e⟩ := hw
  refine ⟨Module.Free.of_basis (chainsBasis 𝔫.X hJ b), fun i z => ?_, fun i n z hz => ?_,
    ⟨⟨F, isBC 𝔫.X hJ w ⟨ι, b, b', e⟩ F hF, deg_eta 𝔫.X F w hF, d_eta 𝔫.X F w hF⟩, fun i z => ?_⟩⟩
  · exact ((isHom_hecke 𝔫.X (hv i) (hv i) i.2).comm z).symm
  · have h := (isHom_hecke 𝔫.X (hv i) (hv i) i.2).deg hz
    rw [add_zero] at h
    exact h
  · exact hecke_eta 𝔫.X (hv i) (hv i) i.2 F w hF z

end ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainBaseChange

theorem ThetaMeasures.EfAuto.CharacteristicZeroChains.chainsFreeAndBaseChange_holds : ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainsFreeAndBaseChange := ThetaMeasures.EfAuto.CharacteristicZeroChains.ChainBaseChange.chainsFreeAndBaseChange_holds
