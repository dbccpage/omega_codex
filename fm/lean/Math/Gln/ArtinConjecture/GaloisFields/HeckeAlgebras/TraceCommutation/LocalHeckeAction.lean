import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.TorusDoubleCosets
import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.SymmetricOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open CategoryTheory NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44
open ArtinGalois.Fam (FiniteAdelicGL₁₁ Fu FuR EquivariantFunctionsRep iK IsDoubleCosetOperator IsReps)

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {x : LocalCorrespondence.LF} {N : ℕ}

theorem morph_ext {ψ ψ' : FuR D U ρ ⟶ FuR D U ρ}
    (h : ∀ F g, (ArtinGalois.Fam.Rep.fn D ψ F).1 g = (ArtinGalois.Fam.Rep.fn D ψ' F).1 g) : ψ = ψ' :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext (h F))))

structure Loc (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) (x : LocalCorrespondence.LF) (N i : ℕ) where
  jw : G x N →* FiniteAdelicGL₁₁ D
  mem_iff : ∀ h, jw h ∈ U ↔ h ∈ J1g (x := x) (n := N) i
  triv : ∀ h (hh : jw h ∈ U), ρ ⟨jw h, hh⟩ = 1
  dec : ∀ u : U, ∃ h ∈ J1g (x := x) (n := N) i, ∃ v : U, (u : FiniteAdelicGL₁₁ D) = jw h * v ∧ ∀ k, Commute (jw k) (v : FiniteAdelicGL₁₁ D)

variable {i : ℕ} (L : Loc U ρ x N i)

theorem Loc.inv (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) {h : G x N} (hh : h ∈ J1g (x := x) (n := N) i) :
    F.1 (g * L.jw h) = F.1 g := by
  have hm := (L.mem_iff _).2 hh
  have e := F.2 ⟨L.jw h, hm⟩ g
  have e2 : ((⟨L.jw h, hm⟩ : U))⁻¹ = ⟨L.jw h⁻¹, (L.mem_iff _).2 ((J1g i).inv_mem hh)⟩ := Subtype.ext (by simp)
  rw [e2, L.triv, Module.End.one_apply] at e
  exact e

def actF (f : G x N → R) (F : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) : M :=
  ∑ᶠ c : G x N ⧸ J1g (x := x) (n := N) i, f c.out • F (g * L.jw c.out)

theorem localHeckeAction_hasFiniteSupport {f : G x N → R} (hf : HasFiniteCosetSupport (J1g i) f) (F : FiniteAdelicGL₁₁ D → M) (g : FiniteAdelicGL₁₁ D) :
    Function.HasFiniteSupport fun c : G x N ⧸ J1g (x := x) (n := N) i => f c.out • F (g * L.jw c.out) :=
  hf.subset fun c hc h => hc (by simp [h])

theorem term_eq {f : G x N → R} (hf : BiInv (J1g i) (J1g i) f) (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) (h : G x N) :
    f (QuotientGroup.mk h : G x N ⧸ J1g i).out • F.1 (g * L.jw (QuotientGroup.mk h : G x N ⧸ J1g i).out) =
      f h • F.1 (g * L.jw h) := by
  have hm := out_mem (J1g (x := x) (n := N) i) h
  have e := L.inv F (g * L.jw h) hm
  rw [mul_assoc, ← map_mul, mul_inv_cancel_left] at e
  rw [out_val hf, e]

theorem localHeckeAction_mul_right {f : G x N → R} (hf : BiInv (J1g i) (J1g i) f) (hfin : HasFiniteCosetSupport (J1g i) f) (F : Fu D U ρ)
    (u : U) (g : FiniteAdelicGL₁₁ D) : actF L f F.1 (g * u) = ρ u⁻¹ (actF L f F.1 g) := by
  obtain ⟨h, hh, v, hu, hv⟩ := L.dec u
  have hρ : ρ u⁻¹ = ρ v⁻¹ := by
    have e : u = ⟨L.jw h, (L.mem_iff _).2 hh⟩ * v := Subtype.ext hu
    rw [e, _root_.mul_inv_rev, map_mul]
    have e2 : ((⟨L.jw h, (L.mem_iff _).2 hh⟩ : U))⁻¹ = ⟨L.jw h⁻¹, (L.mem_iff _).2 ((J1g i).inv_mem hh)⟩ :=
      Subtype.ext (by simp)
    rw [e2, L.triv, mul_one]
  unfold actF
  have hR := (ρ v⁻¹).toAddMonoidHom.map_finsum (localHeckeAction_hasFiniteSupport L hfin F.1 g)
  simp only [LinearMap.toAddMonoidHom_coe] at hR
  rw [hρ, hR]
  refine finsum_eq_of_bijective (fun c : G x N ⧸ J1g (x := x) (n := N) i => h • c) (MulAction.bijective h) fun c => ?_
  have hc : h • c = QuotientGroup.mk (h * c.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  show f c.out • F.1 (g * (u : FiniteAdelicGL₁₁ D) * L.jw c.out) =
    ρ v⁻¹ (f (h • c).out • F.1 (g * L.jw (h • c).out))
  rw [hc, term_eq L hf, biInv_left hf hh, map_smul, ← F.2 v (g * L.jw (h * c.out)), hu, map_mul]
  congr 2
  simp only [mul_assoc, (hv c.out).eq]

def localHeckeActionLinear (f : G x N → R) : Fu D U ρ →ₗ[R] Fu D U ρ :=
  if h : BiInv (J1g i) (J1g i) f ∧ HasFiniteCosetSupport (J1g i) f then
    { toFun := fun F => ⟨actF L f F.1, fun u g => localHeckeAction_mul_right L h.1 h.2 F u g⟩
      map_add' := fun F F' => Subtype.ext (funext fun g => by
        show actF L f (F.1 + F'.1) g = actF L f F.1 g + actF L f F'.1 g
        unfold actF
        rw [← finsum_add_distrib (localHeckeAction_hasFiniteSupport L h.2 F.1 g) (localHeckeAction_hasFiniteSupport L h.2 F'.1 g)]
        simp only [Pi.add_apply, smul_add])
      map_smul' := fun r F => Subtype.ext (funext fun g => by
        show actF L f (r • F.1) g = r • actF L f F.1 g
        unfold actF
        rw [smul_finsum' r (localHeckeAction_hasFiniteSupport L h.2 F.1 g)]
        simp only [Pi.smul_apply, smul_comm r]) }
  else 0

theorem localHeckeActionLinear_val {f : G x N → R} (hf : BiInv (J1g i) (J1g i) f) (hfin : HasFiniteCosetSupport (J1g i) f) (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (localHeckeActionLinear L f F).1 g = actF L f F.1 g := by
  unfold localHeckeActionLinear; rw [dif_pos ⟨hf, hfin⟩]; rfl

def act (f : G x N → R) : FuR D U ρ ⟶ FuR D U ρ :=
  Rep.ofHom ⟨localHeckeActionLinear L f, fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => by
    by_cases h : BiInv (J1g i) (J1g i) f ∧ HasFiniteCosetSupport (J1g i) f
    · show (localHeckeActionLinear L f (EquivariantFunctionsRep D U ρ γ F)).1 g = (EquivariantFunctionsRep D U ρ γ (localHeckeActionLinear L f F)).1 g
      rw [localHeckeActionLinear_val L h.1 h.2]
      show actF L f (fun g' => F.1 ((iK D γ)⁻¹ * g')) g = (localHeckeActionLinear L f F).1 ((iK D γ)⁻¹ * g)
      rw [localHeckeActionLinear_val L h.1 h.2]
      simp only [actF, mul_assoc]
    · unfold localHeckeActionLinear; rw [dif_neg h]; simp)⟩

theorem act_val {f : G x N → R} (hf : BiInv (J1g i) (J1g i) f) (hfin : HasFiniteCosetSupport (J1g i) f) (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (ArtinGalois.Fam.Rep.fn D (act L f) F).1 g = actF L f F.1 g := localHeckeActionLinear_val L hf hfin F g

theorem act_conv {f f' : G x N → R} (hf : BiInv (J1g i) (J1g i) f) (hfin : HasFiniteCosetSupport (J1g i) f)
    (hf' : BiInv (J1g i) (J1g i) f') (hfin' : HasFiniteCosetSupport (J1g i) f') :
    act L f' ≫ act L f = act L (conv (J1g i) f f') := by
  refine morph_ext fun F g => ?_
  have hb := biInv_conv hf hf'
  have hc := finiteSupport_convolution hfin hfin' hf'
  rw [act_val L hb hc]
  show (localHeckeActionLinear L f (localHeckeActionLinear L f' F)).1 g = _
  rw [localHeckeActionLinear_val L hf hfin]
  unfold actF
  let Q := G x N ⧸ J1g (x := x) (n := N) i
  let T : Q → Q → M := fun a c => (f a.out * f' (a.out⁻¹ * c.out)) • F.1 (g * L.jw c.out)
  have inner : ∀ a : Q, f a.out • (localHeckeActionLinear L f' F).1 (g * L.jw a.out) = ∑ᶠ c, T a c := fun a => by
    rw [localHeckeActionLinear_val L hf' hfin']
    unfold actF
    rw [smul_finsum' _ (localHeckeAction_hasFiniteSupport L hfin' F.1 _)]
    refine finsum_eq_of_bijective (fun c : Q => a.out • c) (MulAction.bijective a.out) fun c => ?_
    have hc : a.out • c = QuotientGroup.mk (a.out * c.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    show _ = T a (a.out • c)
    simp only [T, hc]
    rw [smul_smul, mul_assoc, ← map_mul]
    have hm := out_mem (J1g (x := x) (n := N) i) (a.out * c.out)
    have e := L.inv F (g * L.jw (a.out * c.out)) hm
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left] at e
    rw [e]
    congr 2
    rw [show (a.out)⁻¹ * (QuotientGroup.mk (a.out * c.out) : Q).out =
      c.out * ((a.out * c.out)⁻¹ * (QuotientGroup.mk (a.out * c.out) : Q).out) by group, biInv_right hf' hm]
  have supp : ∀ a : Q, Function.HasFiniteSupport fun c : Q => T a c := fun a => by
    refine (hfin'.image fun c : Q => a.out • c).subset fun c hc => ⟨a.out⁻¹ • c, ?_, smul_inv_smul _ _⟩
    have he : a.out⁻¹ • c = QuotientGroup.mk (a.out⁻¹ * c.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    show f' (a.out⁻¹ • c : Q).out ≠ 0
    rw [he, out_val hf']
    intro h0
    exact hc (by simp [T, h0])
  rw [finsum_congr inner, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_, ← finsum_sum_comm _ _ fun a _ => supp a]
  · refine finsum_congr fun c => ?_
    rw [show conv (J1g i) f f' c.out = ∑ a ∈ hfin.toFinset, f a.out * f' (a.out⁻¹ * c.out) from
      finsum_eq_sum_of_support_subset _ (fun a ha => Finset.mem_coe.2 (hfin.mem_toFinset.2 (left_ne_zero_of_mul ha))), Finset.sum_smul]
  · intro a ha
    refine Finset.mem_coe.2 (hfin.mem_toFinset.2 fun h0 => ?_)
    exact ha (finsum_eq_zero_of_forall_eq_zero fun c => by simp [T, show f a.out = 0 from h0])

theorem act_one : act L (fun g => if g ∈ J1g (x := x) (n := N) i then (1 : R) else 0) = 𝟙 (FuR D U ρ) := by
  let f : G x N → R := fun g => if g ∈ J1g (x := x) (n := N) i then 1 else 0
  have hb : BiInv (J1g i) (J1g i) f := fun g j hj j' hj' => if_congr
    (by rw [Subgroup.mul_mem_cancel_right _ hj, Subgroup.mul_mem_cancel_left _ hj']) rfl rfl
  have key : ∀ c : G x N ⧸ J1g (x := x) (n := N) i, f c.out ≠ 0 → c = QuotientGroup.mk 1 := fun c hc => by
    have hk : c.out ∈ J1g (x := x) (n := N) i := by
      by_contra hne
      exact hc (if_neg hne)
    rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, mul_one]
    exact (J1g i).inv_mem hk
  have hfin : HasFiniteCosetSupport (J1g i) f := (Set.finite_singleton _).subset fun c hc => key c hc
  refine morph_ext fun F g => ?_
  rw [act_val L hb hfin]
  show _ = F.1 g
  rw [actF, finsum_eq_single _ (QuotientGroup.mk 1) fun c hne => by
    rw [show f c.out = 0 by by_contra h; exact hne (key c h), zero_smul]]
  rw [term_eq L hb, map_one, mul_one]
  simp [f, (J1g (x := x) (n := N) i).one_mem]

theorem act_sum {ι : Type} (s : Finset ι) {f : ι → G x N → R} (hf : ∀ a ∈ s, BiInv (J1g i) (J1g i) (f a))
    (hfin : ∀ a ∈ s, HasFiniteCosetSupport (J1g i) (f a)) : act L (∑ a ∈ s, f a) = ∑ a ∈ s, act L (f a) := by
  refine morph_ext fun F g => ?_
  rw [act_val L (biInv_sum s hf) (finiteSupport_sum s hfin), actF]
  simp only [Finset.sum_apply, Finset.sum_smul]
  rw [finsum_sum_comm _ _ fun a ha => localHeckeAction_hasFiniteSupport L (hfin a ha) F.1 g]
  refine (Finset.sum_congr rfl fun a ha => (act_val L (hf a ha) (hfin a ha) F g).symm).trans ?_
  exact (map_sum (AddMonoidHom.mk' (fun φ : FuR D U ρ ⟶ FuR D U ρ => (ArtinGalois.Fam.Rep.fn D φ F).1 g) fun _ _ => rfl)
    (fun a => act L (f a)) s).symm

theorem isDoubleCosetOperator_act {mact : FiniteAdelicGL₁₁ D → M →ₗ[R] M} (hm : ∀ h m, mact (L.jw h) m = m) {a : G x N}
    {ψ : FuR D U ρ ⟶ FuR D U ρ} (hψ : IsDoubleCosetOperator D U ρ (L.jw a) mact ψ) : ψ = act L (ind (J1g i) R a) := by
  let J := J1g (x := x) (n := N) i
  let P : G x N → Prop := fun h => ∃ u ∈ J, ∃ u' ∈ J, h = u * a * u'
  let C : Set (G x N ⧸ J) := {c | P c.out}
  have hC : C.Finite := by
    refine (orbit_fin (parahoricSubgroup_le i) (isOpen_parahoricSubgroup i) a).subset fun c hc => ?_
    obtain ⟨u, hu, u', hu', e⟩ := hc
    refine ⟨⟨u, hu⟩, ?_⟩
    show (QuotientGroup.mk (u * a) : G x N ⧸ J) = c
    rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, e, inv_mul_cancel_left]
    exact hu'
  have inj : ∀ c c' : G x N ⧸ J, (L.jw c.out)⁻¹ * L.jw c'.out ∈ U → c = c' := fun c c' h => by
    rw [← map_inv, ← map_mul, L.mem_iff] at h
    rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq]
    exact h
  let Rs : Finset (FiniteAdelicGL₁₁ D) := hC.toFinset.image fun c => L.jw c.out
  have hRs : IsReps D U (L.jw a) Rs := by
    refine ⟨fun y hy => ?_, fun y ⟨v1, hv1, v2, hv2, hy⟩ => ?_⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨u, hu, u', hu', e⟩ := hC.mem_toFinset.1 hc
      exact ⟨_, (L.mem_iff u).2 hu, _, (L.mem_iff u').2 hu', by rw [e, map_mul, map_mul]⟩
    · obtain ⟨h, hh, v, hu, hv⟩ := L.dec ⟨v1, hv1⟩
      let c : G x N ⧸ J := QuotientGroup.mk (h * a)
      have hy' : y = L.jw (h * a) * (v * v2) := by
        rw [hy, show v1 = _ from hu, map_mul, mul_assoc (L.jw h), ← (hv a).eq]
        group
      have ho := out_mem J (h * a)
      have hcC : c ∈ C := ⟨h, hh, (h * a)⁻¹ * c.out, ho, (mul_inv_cancel_left _ _).symm⟩
      have hcy : (L.jw c.out)⁻¹ * y ∈ U := by
        rw [hy', ← mul_assoc, ← map_inv, ← map_mul]
        refine U.mul_mem ((L.mem_iff _).2 ?_) (U.mul_mem v.2 hv2)
        simpa [_root_.mul_inv_rev] using J.inv_mem ho
      refine ⟨L.jw c.out, ⟨Finset.mem_image.2 ⟨c, hC.mem_toFinset.2 hcC, rfl⟩, hcy⟩, fun z ⟨hz, hzy⟩ => ?_⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hz
      rw [inj c' c (by
        have := U.mul_mem hzy (U.inv_mem hcy)
        rwa [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this)]
  refine morph_ext fun F g => ?_
  rw [hψ Rs hRs, act_val L (biInv_ind _ _) (finiteSupport_doubleCosetIndicator (parahoricSubgroup_le i) (isOpen_parahoricSubgroup i) _), Finset.sum_image, actF,
    finsum_eq_sum_of_support_subset _ (s := hC.toFinset) ?_]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [hm, show ind (J1g i) R a c.out = 1 from if_pos (hC.mem_toFinset.1 hc), one_smul]
  · intro c hc
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hc (by show ind (J1g i) R a c.out • _ = 0; rw [show ind (J1g i) R a c.out = 0 from if_neg h, zero_smul])
  · intro c _ c' _ h
    exact inj c c' (by rw [show L.jw c.out = _ from h, inv_mul_cancel]; exact U.one_mem)

end ArtinGaloisProofs.TraceMapHeckeCommute
