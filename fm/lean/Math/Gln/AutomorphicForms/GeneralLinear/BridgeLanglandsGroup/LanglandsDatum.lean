import Gln.AutomorphicForms.GeneralLinear.BridgeLanglandsGroup.Basic

open NumberField Filter Topology Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies
open ReciprocityAllWeights.RankinSelbergTransfers (Integral Whole integral_whole)
open LocalLanglandsTheory (Qb GQ)

abbrev Datum.group {C Ω Z : Type} [Ops C] [TopologicalSpace C] [Fn C] [Ops Ω] [Grp Z] [TopologicalSpace Z] (N : Datum C Ω Z) : Group Z :=
  Group.ofLeftAxioms N.mul_assoc N.one_mul N.inv_mul

variable {C Ω : Type} [CommRing C] [CommRing Ω] [TopologicalSpace C] [Fn C] {Ψ : C ≃+* ℂ} (Θ : Ω ≃+* Qb) (k : Dic Ψ)
def act (σ : GQ) (a : Ω) : Ω := Θ.symm (σ (Θ a))
theorem map_act (σ : GQ) (a : Ω) : Θ (act Θ σ a) = σ (Θ a) := Θ.apply_symm_apply _
theorem act_inj : (act Θ).Injective := fun _ _ h => AlgEquiv.ext (Θ.surjective.forall.2 fun a => Θ.symm.injective (congrFun h a))
theorem act_one (a : Ω) : act Θ 1 a = a := Θ.symm_apply_apply a
theorem act_mul (σ τ : GQ) (a : Ω) : act Θ (σ * τ) a = act Θ σ (act Θ τ a) := congrArg (fun x => Θ.symm (σ x)) (map_act Θ τ a).symm
theorem hom_iff (f : Ω → Ω) : IsHom f ↔ ∃ σ, f = act Θ σ := by
  constructor
  · intro h
    have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
    let F : Qb →ₐ[ℚ] Qb := (Θ.toRingHom.comp ((RingHom.mk' ⟨⟨f, h.1⟩, h.3⟩ h.2).comp Θ.symm.toRingHom)).toRatAlgHom
    exact ⟨.ofBijective F (Algebra.IsAlgebraic.algHom_bijective F),
      funext fun a => ((Θ.symm_apply_apply _).trans (congrArg f (Θ.symm_apply_apply a))).symm⟩
  · rintro ⟨σ, rfl⟩
    let F : Ω ≃+* Ω := Θ.trans (σ.toRingEquiv.trans Θ.symm)
    exact ⟨map_one F, map_add F, map_mul F⟩

section
variable {Θ} {P : Ω → Prop} {𝔓 : Ideal (𝓞 Qb)}
theorem IsImageOfIdeal.symm_mem (h : IsImageOfIdeal Θ P 𝔓) (y : 𝓞 Qb) : P (Θ.symm y) ↔ y ∈ 𝔓 := h.mem (Θ.apply_symm_apply _)
theorem IsImageOfIdeal.nat_mem (h : IsImageOfIdeal Θ P 𝔓) (m : ℕ) : P (nat m) ↔ (m : 𝓞 Qb) ∈ 𝔓 := h.mem (by rw [nat_eq, map_natCast]; rfl)
theorem IsImageOfIdeal.sub_one (h : IsImageOfIdeal Θ P 𝔓) (x y : 𝓞 Qb) : P (Θ.symm y * Θ.symm x + -1) ↔ y * x - 1 ∈ 𝔓 :=
  h.mem (by rw [map_add, map_mul, map_neg, map_one, Θ.apply_symm_apply, Θ.apply_symm_apply, ← sub_eq_add_neg]; rfl)
theorem IsImageOfIdeal.over (h : IsImageOfIdeal Θ P 𝔓) (m : 𝔓.IsMaximal) : ReciprocityAllWeights.RankinSelbergTransfers.Over (fun x => x) P P where
  integral x a := let ⟨y, _, e⟩ := (h x).1 a; (Θ.symm_apply_eq.2 e : Θ.symm y = x) ▸ ReciprocityAllWeights.RankinSelbergTransfers.Integral.whole y.2 Θ.symm.toRingHom
  zero := (h.mem (y := 0) (map_zero Θ)).2 𝔓.zero_mem
  add x y a b := let ⟨u, p, e⟩ := (h x).1 a; let ⟨v, q, f⟩ := (h y).1 b
    (h _).2 ⟨u + v, 𝔓.add_mem p q, (congrArg₂ (· + ·) e f).trans (map_add Θ _ _).symm⟩
  mul x y a b := let ⟨v, q, f⟩ := (h y).1 b
    (h _).2 ⟨⟨Θ x, map_isIntegral_int Θ.toRingHom ((integral_whole x).1 a)⟩ * v, 𝔓.mul_mem_left _ q, (congrArg (Θ x * ·) f).trans (map_mul Θ _ _).symm⟩
  ne a := m.ne_top ((Ideal.eq_top_iff_one _).2 ((h.mem (y := 1) (map_one Θ)).1 a))
  max := (all_int (Θ := Θ)).2 fun x a => by
    obtain ⟨y, z, p, e⟩ := m.exists_inv fun b => a ((h.symm_mem x).2 b)
    refine ⟨Θ.symm y, ReciprocityAllWeights.RankinSelbergTransfers.Integral.whole y.2 Θ.symm.toRingHom, (h.sub_one x y).2 ?_⟩
    rw [← e, sub_add_cancel_left]
    exact 𝔓.neg_mem p
  lies _ _ := Iff.rfl
theorem IsImageOfIdeal.isMaximal (h : IsImageOfIdeal Θ P 𝔓) (m : ReciprocityAllWeights.RankinSelbergTransfers.Over (fun x => x) P P) : 𝔓.IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun a => m.ne ((h.mem (y := 1) (map_one Θ)).2 a), fun J x le a b => ?_⟩
  obtain ⟨y, p, q⟩ := (all_int (Θ := Θ)).1 m.max x fun c => a ((h.symm_mem x).1 c)
  refine (all_int (Θ := Θ) (p := fun y => P (y * Θ.symm x + -1) → 1 ∈ J)).2 (fun y q => ?_) y p q
  simpa using J.sub_mem (J.mul_mem_left y b) (le ((h.sub_one x y).1 q))
variable (Θ) (m : ReciprocityAllWeights.RankinSelbergTransfers.Over (fun x => x) P P)
def ideal : Ideal (𝓞 Qb) where
  carrier := {y | P (Θ.symm y)}
  zero_mem' := (congrArg P (map_zero Θ.symm)).mpr m.zero
  add_mem' a b := (congrArg P (map_add Θ.symm _ _)).mpr (m.add _ _ a b)
  smul_mem' x _ b := (congrArg P (map_mul Θ.symm _ _)).mpr (m.mul _ _ (ReciprocityAllWeights.RankinSelbergTransfers.Integral.whole x.2 Θ.symm.toRingHom) b)
theorem Idl_ideal_holds : IsImageOfIdeal Θ P (ideal Θ m) := fun x =>
  ⟨fun a => ⟨⟨Θ x, map_isIntegral_int Θ.toRingHom ((integral_whole x).1 (m.integral x a))⟩, (congrArg P (Θ.symm_apply_apply x)).mpr a, rfl⟩,
    fun ⟨_, a, e⟩ => (congrArg P (Θ.symm_apply_eq.2 e)).mp a⟩
end

theorem su_mul_iff {a b c : SU2 C} : c.1 = mul a.1 b.1 ↔ su k c = su k a * su k b := by
  rw [← (mm_injective Ψ).eq_iff, matrixMap_mul]; exact ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩
theorem st_eq {u : Star C} {x : C} {v : ℂˣ} (e : Ψ x = v) : u.1 = x ↔ st k.iso u = v := by
  rw [← Ψ.injective.eq_iff, e, ← st_val k.iso, Units.ext_iff]
theorem st_mul {a b c : Star C} : c.1 = a.1 * b.1 ↔ st k.iso c = st k.iso a * st k.iso b :=
  st_eq k (by rw [map_mul, Units.val_mul, st_val, st_val])
theorem st_neg {u : Star C} : u.1 = -1 ↔ st k.iso u = -1 := st_eq k (by simp)
theorem st_conj_iff {u u' : Star C} : u'.1 = cj u.1 ↔ (st k.iso u' : ℂ) = conj (st k.iso u : ℂ) := by
  rw [← Ψ.injective.eq_iff, k.cj, st_val, st_val]

section
variable (D : LocalLanglandsTheory.Datum)
theorem deg_to {p : Primes} {σ : GQ} {m : ℤ} (h : Deg (fun x => ∃ y ∈ D.P (pr p), (y : Qb) = Θ x) p.1 (act Θ σ) m) : LocalLanglandsTheory.Deg (D.P (pr p)) (pr p) σ m :=
  (deg_iff (fun _ => Iff.rfl) (map_act Θ σ) _ m).1 h
def toWords : Datum C Ω D.Z where
  mul_assoc := mul_assoc
  one_mul := one_mul
  inv_mul := inv_mul_cancel
  mul_cont := continuous_mul
  inv_cont := continuous_inv
  gal g := act Θ (D.gal g)
  gal_one a := (congrArg (act Θ · a) (map_one D.gal)).trans (act_one Θ a)
  gal_mul g h a := (congrArg (act Θ · a) (map_mul D.gal g h)).trans (act_mul Θ _ _ a)
  onto f := (hom_iff Θ f).trans D.onto.exists
  isOpen a := by simpa only [act, Θ.symm_apply_eq] using D.isOpen (Θ a)
  P p x := ∃ y ∈ D.P (pr p), (y : Qb) = Θ x
  max p := ⟨IsImageOfIdeal.over (fun _ => Iff.rfl) (D.max _).1, (IsImageOfIdeal.nat_mem (fun _ => Iff.rfl) _).2 (D.max (pr p)).2⟩
  w p := Function.extend (act Θ) (D.w (pr p)) fun _ => 1
  w_mul p g h m n a b := by
    simp only [(act_inj Θ).extend_apply]
    exact (congrArg _ (map_mul D.gal g h)).trans (D.w_mul _ _ _ m n (deg_to Θ D a) (deg_to Θ D b))
  w_gal p g n a := by rw [(act_inj Θ).extend_apply, D.w_gal _ _ n (deg_to Θ D a)]
  w_cont p U u := (ex_fix fun g => map_act Θ (D.gal g)).2 <| (D.w_cont (pr p) U u).imp fun A h g a b => by
    rw [(act_inj Θ).extend_apply]; exact h _ (deg_to Θ D a) b
  s p c := D.s (pr p) (su k c)
  s_mul p _ _ _ e := (congrArg _ ((su_mul_iff k).1 e)).trans (map_mul (D.s (pr p)) _ _)
  s_cont p := (D.s_cont _).comp (su k).continuous
  s_gal p c a := by rw [D.s_gal, act_one]
  comm p g n c a := by rw [(act_inj Θ).extend_apply]; exact D.comm _ _ n _ (deg_to Θ D a)
  e := (em Ψ Ω).symm (D.e.comp Θ.toRingHom)
  ι u := D.ι (st k.iso u)
  ι_mul _ _ _ e := (congrArg _ ((st_mul k).1 e)).trans (map_mul D.ι _ _)
  ι_cont := D.ι_cont.comp (st k.iso).continuous
  ι_gal u a := by rw [D.ι_gal, act_one]
  j := D.j
  j_sq _ e := D.j_sq.trans (congrArg _ ((st_neg k).1 e).symm)
  j_conj _ _ e := D.j_conj _ _ ((st_conj_iff k).1 e)
  j_gal a := Ψ.symm_apply_eq.2 <| ((congrArg D.e (map_act Θ _ a)).trans (D.j_gal _)).trans ((k.cj _).trans (congrArg _ (Ψ.apply_symm_apply _))).symm

theorem toWords_match : Match Θ k D (toWords Θ k D) :=
  ⟨fun _ => map_act Θ _, fun _ _ => Iff.rfl, fun p g => (act_inj Θ).extend_apply (D.w (pr p)) (fun _ => 1) (D.gal g), fun _ _ => rfl, fun _ => Ψ.apply_symm_apply _, fun _ => rfl, rfl⟩
end

variable {Z : Type} [Group Z] [TopologicalSpace Z] (N : Datum C Ω Z)
theorem ex_gal : ∃ γ : Z →* GQ, ∀ g, act Θ (γ g) = N.gal g := by
  choose γ h using fun g => (hom_iff Θ _).1 ((N.onto _).2 ⟨g, rfl⟩)
  refine ⟨.mk' γ fun g g' => act_inj Θ (funext fun a => ?_), fun g => (h g).symm⟩
  rw [act_mul, ← h, ← h, ← h]; exact N.gal_mul g g' a
def galOf : Z →* GQ := (ex_gal Θ N).choose
theorem act_gal (g : Z) : act Θ (galOf Θ N g) = N.gal g := (ex_gal Θ N).choose_spec g
theorem map_gal (g : Z) (a : Ω) : Θ (N.gal g a) = galOf Θ N g (Θ a) := act_gal Θ N g ▸ map_act Θ _ a
theorem gal_surj : Function.Surjective (galOf Θ N) := fun σ =>
  ((N.onto _).1 ((hom_iff Θ _).2 ⟨σ, rfl⟩)).imp fun g e => act_inj Θ ((act_gal Θ N g).trans e.symm)
theorem gal_eq_one {g : Z} (h : ∀ a, N.gal g a = a) : galOf Θ N g = 1 :=
  act_inj Θ ((act_gal Θ N g).trans (funext fun a => (h a).trans (act_one Θ a).symm))
theorem deg_of {p : Nat.Primes} {g : Z} {m : ℤ} (h : LocalLanglandsTheory.Deg (ideal Θ (N.max (pr.symm p)).1) p (galOf Θ N g) m) : Deg (N.P (pr.symm p)) (pr.symm p).1 (N.gal g) m :=
  (deg_iff (Idl_ideal_holds Θ _) (map_gal Θ N g) _ m).2 h
def ofWords : LocalLanglandsTheory.Datum where
  Z := Z
  tg := { continuous_mul := N.mul_cont, continuous_inv := N.inv_cont }
  gal := galOf Θ N
  onto := gal_surj Θ N
  isOpen := Θ.surjective.forall.2 fun a => by simpa only [← map_gal, Θ.injective.eq_iff] using N.isOpen a
  P p := ideal Θ (N.max (pr.symm p)).1
  max p := ⟨(Idl_ideal_holds Θ _).isMaximal (N.max _).1, ((Idl_ideal_holds Θ _).nat_mem _).1 (N.max (pr.symm p)).2⟩
  w p σ := N.w (pr.symm p) (act Θ σ)
  w_mul p := (gal_surj Θ N).forall₂.2 fun g h m n a b => by
    rw [← map_mul, act_gal, act_gal, act_gal]; exact N.w_mul _ g h m n (deg_of Θ N a) (deg_of Θ N b)
  w_gal p := (gal_surj Θ N).forall.2 fun g n a => act_inj Θ (by rw [act_gal, act_gal]; exact N.w_gal _ g n (deg_of Θ N a))
  w_cont p U u := ((ex_fix (map_gal Θ N)).1 (N.w_cont (pr.symm p) U u)).imp fun A h => (gal_surj Θ N).forall.2 fun g a b => by
    rw [act_gal]; exact h g (deg_of Θ N a) b
  s p := .mk' (fun c => N.s (pr.symm p) ((su k).symm c)) fun a b => N.s_mul _ _ _ _ ((su_mul_iff k).2 (by simp only [Homeomorph.apply_symm_apply]))
  s_cont p := (N.s_cont _).comp (su k).symm.continuous
  s_gal p c := gal_eq_one Θ N (N.s_gal _ _)
  comm p := (gal_surj Θ N).forall.2 fun g n c a => by rw [act_gal]; exact N.comm _ g n _ (deg_of Θ N a)
  e := (em Ψ Ω N.e).comp Θ.symm.toRingHom
  ι := .mk' (fun u => N.ι ((st k.iso).symm u)) fun a b => N.ι_mul _ _ _ ((st_mul k).2 (by simp only [Homeomorph.apply_symm_apply]))
  ι_cont := N.ι_cont.comp (st k.iso).symm.continuous
  ι_gal u := gal_eq_one Θ N (N.ι_gal _)
  j := N.j
  j_sq := N.j_sq _ ((st_neg k).2 ((st k.iso).apply_symm_apply _))
  j_conj u u' e := N.j_conj _ _ ((st_conj_iff k).2 (by simpa only [Homeomorph.apply_symm_apply] using e))
  j_gal := Θ.surjective.forall.2 fun a => by
    show Ψ (N.e.1 (act Θ _ a)) = conj (Ψ (N.e.1 (Θ.symm (Θ a))))
    rw [act_gal, N.j_gal, k.cj, Θ.symm_apply_apply]

theorem ofWords_match : Match Θ k (ofWords Θ k N) N :=
  ⟨map_gal Θ N, fun p => Idl_ideal_holds Θ (N.max p).1, fun p g => congrArg (N.w p) (act_gal Θ N g).symm, fun p c => congrArg (N.s p) ((su k).symm_apply_apply c).symm,
    fun a => congrArg (fun x => Ψ (N.e.1 x)) (Θ.symm_apply_apply a).symm, fun u => congrArg N.ι ((st k.iso).symm_apply_apply u).symm, rfl⟩

end GeneralLinearForms.CompletedLFunctionComparison
