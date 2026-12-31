import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Nakayama
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Truncation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.FreeOverGroupRing
noncomputable section
namespace ArtinSoluble.R.Glue
open Function ArtinSoluble.Cech
variable {S Υ : Type} [CommRing S] [Group Υ] [Fintype Υ] {v : S} {p : ℕ} [Fact p.Prime]

@[reducible] def Obj.prod (X Y : Obj Υ v) : Obj Υ v where
  M := X.M × Y.M
  M' := X.M' × Y.M'
  ρ := X.ρ.prod Y.ρ
  ν := X.ν.prodMap Y.ν
  nice := X.nice.prod Y.nice
  ind := by
    obtain ⟨θ, h⟩ := X.ind; obtain ⟨θ', h'⟩ := Y.ind
    exact ⟨θ.prodMap θ', fun x => Prod.ext (Prod.fst_sum.trans (h x.1)) (Prod.snd_sum.trans (h' x.2))⟩
  surj := X.surj.prodMap Y.surj
  ker x := by simp [X.ker, Y.ker, norm_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

@[reducible] def Obj.zero : Obj Υ v where
  M := Unit
  M' := Unit
  ρ := 1
  ν := .id
  nice := ⟨fun a => ⟨a, fun _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  ind := ⟨0, fun _ => rfl⟩
  surj := surjective_id
  ker := by simp

section Free
variable {M : Type} [AddCommGroup M] [Module S M] {ι : Type} [Fintype ι]

variable (S Υ ι) in
def freeRep : Representation S Υ (ι → Υ → S) where
  toFun g := ⟨⟨fun x i h => x i (g⁻¹ * h), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := LinearMap.ext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => by simp [mul_assoc]

omit [Fintype Υ] [Fintype ι] in
@[simp] theorem freeRep_apply (g x i h) : freeRep S Υ ι g x i h = x i (g⁻¹ * h) := rfl

variable (Υ ι v) in
def freeAug : (ι → Υ → S) →ₗ[S] ι → S ⧸ Ideal.span {v} := (Submodule.mkQ _ ∘ₗ ∑ g, LinearMap.proj g).compLeft ι

omit [Group Υ] [Fintype ι] in
theorem freeAug_apply (x i) : freeAug Υ v ι x i = Ideal.Quotient.mk _ (∑ g, x i g) := by simp [freeAug]

@[reducible] def Obj.free (hS : Nice v S) (e : M ≃ₗ[S] (ι → S ⧸ Ideal.span {v})) : Obj Υ v where
  M := ι → Υ → S
  M' := M
  ρ := freeRep S Υ ι
  ν := e.symm.toLinearMap ∘ₗ freeAug Υ v ι
  nice := .pi fun _ => .pi fun _ => hS
  ind := by
    classical
    exact ⟨LinearMap.mulLeft S fun _ h => if h = 1 then 1 else 0, fun x => by ext; simp [inv_mul_eq_one]⟩
  surj := e.symm.surjective.comp fun y => by
    classical
    choose x hx using fun i => Ideal.Quotient.mk_surjective (y i)
    exact ⟨fun i => Pi.single 1 (x i), funext fun i => by simp [freeAug_apply, hx]⟩
  ker x := by
    have this i h : (freeRep S Υ ι).norm x i h = ∑ g, x i g := by
      simp only [norm_apply, Finset.sum_apply]
      exact ((Equiv.inv Υ).trans (.mulRight h)).sum_comp (x i)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, funext_iff, freeAug_apply, this,
      Pi.zero_apply, Ideal.Quotient.eq_zero_iff_dvd]
    exact ⟨fun h => ⟨fun i _ => (h i).choose, fun i _ => (h i).choose_spec.symm⟩, fun ⟨y, h⟩ i => ⟨_, (h i 1).symm⟩⟩

theorem exists_lift (hS : Nice v S) (e : M ≃ₗ[S] (ι → S ⧸ Ideal.span {v})) {Y Z : Obj Υ v} {β : Mor Y Z} (hβ : β.Lifts)
    (a : M →ₗ[S] Y.M') (h : ∀ x, β.f' (a x) = 0) : ∃ α : Mor (.free hS e) Y, α.f' = a ∧ ∀ x, β.f (α.f x) = 0 := by
  classical
  choose y h₁ h₂ using fun i => hβ _ (h (e.symm (Pi.single i 1)))
  obtain ⟨f, hf⟩ : ∃ f : (ι → Υ → S) →ₗ[S] Y.M, ∀ x, f x = ∑ i, ∑ g, x i g • Y.ρ g (y i) :=
    ⟨⟨⟨fun x => ∑ i, ∑ g, x i g • Y.ρ g (y i), by simp [add_smul, Finset.sum_add_distrib]⟩, by simp [mul_smul, Finset.smul_sum]⟩, fun _ => rfl⟩
  refine ⟨⟨f, a, fun g x => ?_, fun x => ?_⟩, rfl, fun x => by simp [hf, β.equiv, h₁]⟩
  · simp only [hf, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Fintype.sum_equiv (.mulLeft g) _ _ (by simp)).symm
  · have : freeAug Υ v ι x = ∑ i, (∑ g, x i g) • Pi.single i 1 := by
      ext i; simp [freeAug_apply, Pi.single_apply, Algebra.smul_def]
    simp [hf, this, Obj.ν_ρ, h₂, Finset.sum_smul]

end Free

theorem Obj.induced {H : Type} [Group H] {N : Subgroup H} [N.Normal] [Fintype (H ⧸ N)] (X : Obj (H ⧸ N) v) :
    Induced N (X.ρ.comp (QuotientGroup.mk' N)) := by
  obtain ⟨θ, h⟩ := X.ind
  exact ⟨fun g hg x => by simp [(QuotientGroup.eq_one_iff g).2 hg], θ, by simpa [finsum_eq_sum_of_fintype] using h⟩

variable {H : Type} [Group H] {N : Subgroup H} [N.Normal] [Fintype (H ⧸ N)]

theorem lift_model (hΥ : IsPGroup p (H ⧸ N)) (hp : v ∣ p) (hS : Nice v S) {C C' : Cx S} (ν : Cx.Hom C C')
    (ρ : ∀ n, Representation S (H ⧸ N) (C.X n)) (hρ : ∀ n g x, C.d n (ρ n g x) = ρ _ g (C.d n x))
    (nice : ∀ n, Nice v (C.X n)) (ind : ∀ n, ∃ θ : C.X n →ₗ[S] C.X n, ∀ x, ∑ g, ρ n g (θ (ρ n g⁻¹ x)) = x)
    (surj : ∀ n, Surjective (ν.f n)) (ker : ∀ n x, ν.f n x = 0 ↔ ∃ y, v • y = (ρ n).norm x)
    {short : Prop} (hM : HasModel v short C') (ρZ : Representation S H (trunc C).Z) (hZ : ∀ g x, (ρZ g x).1 = ρ 2 g x.1) :
    (∀ x, C.d 3 x = 0 → ∃ y, C.d 2 y = x) ∧ InducedMod p N ρZ ∧ ∃ P : (trunc C).Res,
      Module.Free S P.P0 ∧ Module.Free S P.P1 ∧ Module.Free S P.P2 ∧ Module.Finite S P.P1 ∧ Module.Finite S P.P2 ∧
        (short → Subsingleton P.P0) := by
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨h3, P, ⟨ι0, _, ⟨e0⟩⟩, ⟨ι1, _, ⟨e1⟩⟩, ⟨ι2, _, ⟨e2⟩⟩, sh⟩ := hM
  let X n : Obj (H ⧸ N) v := ⟨C.X n, C'.X n, ρ n, ν.f n, nice n, ind n, surj n, ker n⟩
  let d n : Mor (X n) (X (n + 1)) := ⟨C.d n, C'.d n, hρ n, fun x => (ν.comm n x).symm⟩
  obtain ⟨E3, L3⟩ := devissage hΥ hp (d 2) (d 3) (C.dd 2) h3
  obtain ⟨a, ha, da⟩ := exists_lift hS e2 L3 (Submodule.subtype _ ∘ₗ P.a2) fun x => (P.a2 x).2
  let c2 : Mor ((Obj.free hS e2).prod (X 1)) (X 2) :=
    ⟨a.f ∘ₗ LinearMap.fst .. - (d 1).f ∘ₗ LinearMap.snd .., a.f' ∘ₗ LinearMap.fst .. - (d 1).f' ∘ₗ LinearMap.snd ..,
      fun g x => (congrArg₂ (· - ·) (a.equiv g x.1) ((d 1).equiv g x.2)).trans (map_sub _ _ _).symm,
      fun x => (map_sub _ _ _).trans (congrArg₂ (· - ·) (a.comm x.1) ((d 1).comm x.2))⟩
  have hc2 x : c2.f' x = (P.a2 x.1).1 - C'.d 1 x.2 := congrArg (· - _) (LinearMap.congr_fun ha x.1)
  obtain ⟨E2, L2⟩ := devissage hΥ hp c2 (d 2)
    (fun x => (map_sub _ _ _).trans (sub_eq_zero.2 ((da x.1).trans (C.dd 1 x.2).symm))) fun y hy => by
      obtain ⟨x, c, e⟩ := P.surj ⟨y, hy⟩
      exact ⟨(x, c), (hc2 _).trans (sub_eq_of_eq_add (congrArg Subtype.val e))⟩
  obtain ⟨c1, hc1, d1⟩ := exists_lift hS e1 L2 (P.d1.prod P.a1) fun x =>
    (hc2 _).trans (sub_eq_zero.2 (congrArg Subtype.val (P.comm x)))
  obtain ⟨E1, L1⟩ := devissage hΥ hp c1 c2 d1 fun y hy => by
    obtain ⟨x, e, e'⟩ := P.ex2 y.1 y.2 (Subtype.ext (sub_eq_zero.1 ((hc2 _).symm.trans hy)))
    exact ⟨x, hc1 ▸ Prod.ext e e'⟩
  obtain ⟨c0, hc0, d0⟩ := exists_lift hS e0 L1 P.d0 fun x => hc1 ▸ Prod.ext (P.dd x) (P.a1_d0 x)
  obtain ⟨E0, -⟩ := devissage hΥ hp c0 c1 d0 fun y hy => by
    rw [hc1] at hy; rw [hc0]; exact P.ex1 y (congrArg Prod.fst hy) (congrArg Prod.snd hy)
  have inj {Y Z : Obj (H ⧸ N) v} (β : Mor Y Z) (h : Injective β.f') : Injective β.f :=
    (injective_iff_map_eq_zero _).2 fun y hy => ((devissage hΥ hp (X := .zero) ⟨0, 0, by simp, by simp⟩ β (by simp)
      fun y hy => ⟨0, h (by simp [hy])⟩).1 y hy).choose_spec.symm
  let Q : (trunc C).Res :=
    { P0 := ι0 → H ⧸ N → S, P1 := ι1 → H ⧸ N → S, P2 := ι2 → H ⧸ N → S
      d0 := c0.f
      d1 := LinearMap.fst .. ∘ₗ c1.f
      a1 := LinearMap.snd .. ∘ₗ c1.f
      a2 := a.f.codRestrict (LinearMap.ker (C.d 2)) da
      dd := fun x => congrArg Prod.fst (d0 x)
      a1_d0 := fun x => congrArg Prod.snd (d0 x)
      comm := fun x => Subtype.ext (sub_eq_zero.1 (d1 x))
      inj := inj c0 (hc0 ▸ P.inj)
      ex1 := fun x e e' => E0 x (Prod.ext e e')
      ex2 := fun x c e => (E1 (x, c) (sub_eq_zero.2 (congrArg Subtype.val e))).imp fun _ => Prod.ext_iff.1
      surj := fun z => (E2 z.1 z.2).elim fun x e => ⟨x.1, x.2, Subtype.ext (eq_add_of_sub_eq e)⟩ }
  have p0 := (Fact.out : p.Prime).ne_zero
  refine ⟨E3, ?_, Q, inferInstanceAs (Module.Free S (ι0 → H ⧸ N → S)), inferInstanceAs (Module.Free S (ι1 → H ⧸ N → S)),
    inferInstanceAs (Module.Free S (ι2 → H ⧸ N → S)), inferInstanceAs (Module.Finite S (ι1 → H ⧸ N → S)),
    inferInstanceAs (Module.Finite S (ι2 → H ⧸ N → S)), fun h => ?_⟩
  · exact InducedMod.of_res Q (Obj.free hS e0).induced.mod (Obj.free hS e1).induced.mod (Obj.free hS e2).induced.mod
      (X 1).induced.mod (fun g => c0.equiv g) (fun g x => congrArg Prod.fst (c1.equiv g x))
      (fun g x => congrArg Prod.snd (c1.equiv g x)) (fun g x => Subtype.ext (by rw [hZ]; exact a.equiv g x))
      (fun g x => Subtype.ext (by rw [hZ]; exact hρ 1 g x)) ((Obj.free hS e2).nice.nat p p0) ((nice 1).nat p p0)
      fun x e => Subtype.ext ((nice 2).nat p p0 _ (congrArg Subtype.val e))
  · have := sh h
    exact (inj (Y := .free hS e0) (Z := .zero) ⟨0, 0, by simp, by simp⟩ (injective_of_subsingleton _)).subsingleton

end ArtinSoluble.R.Glue
