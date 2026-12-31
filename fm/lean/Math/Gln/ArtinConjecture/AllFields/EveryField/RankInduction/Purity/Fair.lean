import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Sums
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Quotient
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.Points
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔶 𝔰 𝔭 𝔮 I : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem quot_der {R : Type} [CommRing R] [Algebra O R] {I : Ideal R} {d} (h : d ∈ Tan (Ideal.Quotient.mkₐ O I) I) :
    ∃ δ : R ⧸ I →+ R ⧸ I, (∀ x y, δ (x * y) = x * δ y + y * δ x) ∧ (∀ c, δ (Ideal.Quotient.mk I (algebraMap O R c)) = 0) ∧ ∀ r, δ (Ideal.Quotient.mk I r) = d r :=
  ⟨QuotientAddGroup.lift I.toAddSubgroup d.toAddMonoidHom h.2, Ideal.Quotient.mk_surjective.forall₂.2 h.1,
    fun c => show d (algebraMap O R c) = 0 by rw [Algebra.algebraMap_eq_smul_one, map_smul, show d 1 = 0 by simpa using h.1 1 1, smul_zero], fun _ => rfl⟩

theorem sums_ring (l : sols O n S ≤ I) (l' : I ≤ 𝔭) (q : 𝔭.IsPrime) : ∃ (X : Type) (_ : CommRing X) (_ : IsCNL X) (_ : PComplete p X) (π : 𝒰 O D.K n →+* X),
    Function.Surjective π ∧ RingHom.ker π = I ∧ ∀ d ∈ Tan (Ideal.Quotient.mkₐ O I) I, ∃ δ : X →+ X, (∀ x y, δ (x * y) = x * δ y + y * δ x) ∧
      (∀ c, δ (π (algebraMap O _ c)) = 0) ∧ ∀ r y, d r = Ideal.Quotient.mk I y → δ (π r) = π y := by
  have c := Smo.isCompleteNoetherianLocal_quotient_of_le l l' q
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
  have := AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K n)
  have m := map_nonunit (Ideal.Quotient.mk I) _ (map_nonunit (algebraMap O (𝒰 O D.K n)) _ (PComplete.mem_maximalIdeal p O))
  rw [map_natCast, map_natCast] at m
  exact ⟨_, _, c, .of_mem _ m, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker, fun d h => (quot_der h).imp fun δ k => ⟨k.1, k.2.1, fun r _ => (k.2.2 r).trans⟩⟩

theorem sols_sums : sols O n S ≤ sums O C b S := le_sup_of_le_left le_sup_left

variable (e : C.k' = 0)
include e

theorem sums_model {X : Type} [CommRing X] [IsCNL X] [PComplete p X] {π : 𝒰 O D.K n →+* X} (su : Function.Surjective π) (k : RingHom.ker π = sums O C b S) :
    ∃ ρ : MatRep D.K.G (Fin (C.k + 1)) X, (∀ g i l, ρ g i l = π (quot O C g i l)) ∧ ∃ r μ B B', Model (r := r) S ρ μ B B' := by
  have := IsLocalHom.of_surjective π su
  have l : sols O n S ⊔ tIdeal O D n {C.edge} ≤ RingHom.ker π := by
    rw [k]; exact sup_le sols_sums (Ideal.span_le.2 (Set.image_subset_iff.2 (zero_condition_all_le_iff.1 (zero_condition_all_le_sums (O := O) (C := C) (b := b) (S := S))).2))
  exact ⟨quotRep C π 1, fun g i j => (congrFun₂ (DirectSums.quotRep_eq e l 1 g) i j).trans (one_mul _), exists_model (DirectSums.quotRep_isRep e l)⟩

theorem sums_not_easy [𝔮.IsPrime] (l : sums O C b S ≤ 𝔮) (ch : (p : 𝒰 O D.K n) ∉ 𝔮) (h₀ : 0 < corank C S 𝔮 0) (h₁ : 0 < corank C S 𝔮 1) (q : 𝔭.IsPrime) (l' : 𝔮 ≤ 𝔭) :
    ¬ Easy C S 𝔭 := by
  obtain ⟨X, _, _, _, π, su, k, -⟩ := sums_ring sols_sums l ‹_›
  obtain ⟨ρ, eq, r, μ, B, B', M⟩ := sums_model e su k
  exact M.not_easy su eq (k.trans_le l) ch h₀ h₁ q l'

theorem sums_seed (h : Seed b 𝔶 S 𝔰) : Simple C S (sum C 𝔰) := by
  obtain ⟨q, t, -, x, hx, sd, ch, -⟩ := h.seed 0 0
  have l := sums_le_sum (C := C) (h.zero_condition_all_le _)
  obtain ⟨X, _, _, _, π, su, k, -⟩ := sums_ring sols_sums l inferInstance
  obtain ⟨ρ, eq, r, μ, B, B', M⟩ := sums_model e su k
  obtain ⟨Y, _, _, _, φ, x, _, ker, hx, sd, ch⟩ : ∃ (Y : Type) (_ : CommRing Y) (_ : IsCNL Y) (_ : IsDomain Y) (φ : 𝒰 O D.K n →+* Y) (x : ArtinAllFields.Pt ℤ_[p] (S.Tor (n + 1)) Y),
      IsLocalHom φ ∧ (∀ r, φ r = 0 ↔ r ∈ 𝔰) ∧ (∀ g i, x.chr (S.glob i (S.toCl g)) = φ (((uS O D.K n).x g).y i i)) ∧ S.IsSeed (S.ratios (RingHom.ker x)) ∧
        S.IsChain (S.ratios (RingHom.ker x)) :=
    ⟨_ ⧸ 𝔰, _, Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) (le_sup_left.trans (h.zero_condition_all_le ∅)) le_rfl q, inferInstance, Ideal.Quotient.mk 𝔰, x, .of_surjective _ Ideal.Quotient.mk_surjective,
      fun _ => Ideal.Quotient.eq_zero_iff_mem, hx, sd.seed, ch⟩
  have hp : (p : Y) = 0 := (map_natCast φ p).symm.trans ((ker _).2 h.p_mem)
  have : PComplete p Y := .of_mem (maximalIdeal Y) (hp ▸ zero_mem _)
  obtain ⟨f, hf⟩ : ∃ f : X →+* Y, ∀ r, f (π r) = φ (sumMap O D C r) :=
    ⟨π.liftOfSurjective su ⟨φ.comp (sumMap O D C).toRingHom, fun r m => (ker (sumMap O D C r)).2 (l (k.le m))⟩, π.liftOfRightInverse_comp_apply _ _ _⟩
  have := IsLocalHom.of_surjective π su
  have : IsLocalHom f := ⟨su.forall.2 fun r u => by rw [hf] at u; exact ((u.of_map φ).of_map (sumMap O D C)).map π⟩
  refine (M.dict su eq inferInstance (P := (⊥ : Ideal Y).comap f) (fun r => by rw [Ideal.mem_comap, hf, Ideal.mem_bot, ker, Ideal.mem_comap])
    (by rw [Ideal.mem_comap, map_natCast]; exact h.p_mem)).2 ((sim_map f).1 ((M.gen.map M.rep f).end_seed (M.rep.localHom f) e (f.comp π)
      (fun g i l => congrArg f (eq g i l)) hp (fun j => ?_) (fun g i => ?_) sd ch))
  · rw [RingHom.comp_apply, hf, ker, show sumMap O D C ((uS O D.K n).t j) = if j.1 = C.edge then 0 else (uS O D.K n).t j from congrArg (·.t j) (map_sumMap (O := O) (D := D) (C := C))]
    split_ifs; exacts [zero_mem _, t j]
  · rw [hx, RingHom.comp_apply, hf, show sumMap O D C (((uS O D.K n).x g).y i i) = _ from congrArg (fun P => (P.x g).y i i) (map_sumMap (O := O) (D := D) (C := C))]
    exact congrArg φ (if_neg fun ⟨j, _, k⟩ => by omega).symm

theorem fair_of_isVersal_sums (y : IsBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ 𝔰 z, Clear (C.c + b) 𝔶 S 𝔰 → Btw (sums O C (C.c + b) S) z (sum C 𝔰) →
    ∀ (κ : Type) [Field κ] [CharP κ p] [Algebra (𝒰 O D.K n ⧸ z) κ], Function.Injective (algebraMap (𝒰 O D.K n ⧸ z) κ) →
    IsVersal (𝒰 O D.K n ⧸ z) S (quotRep C ((algebraMap _ κ).comp (Ideal.Quotient.mk z)) 1) {g | ∃ v, Wild v ∧ g ∈ Dec v} → VersalConsequences C (C.c + b) S z := by
  have lv : ∀ᶠ S in high A, S.IsDeep ∧ S.Large := Filter.eventually_inf_principal.2 (far_isLevel.mono fun _ h k => ⟨h.2, k⟩)
  filter_upwards [sums_smooth e y b, sums_twist e y (C.c + b), lv]
  rintro S sm ⟨u, u0, tw⟩ ⟨dp, hS⟩ 𝔰 z cl w κ _ _ _ inj v
  have := w.1
  obtain ⟨X, _, _, _, π, su, k, der⟩ := sums_ring sols_sums w.2 w.1
  obtain ⟨ρ, eq, r, μ, B, B', M⟩ := sums_model e su k
  have : PerfectField (ResidueField X) := by
    have := IsLocalHom.of_surjective π su
    have := AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K n)
    refine .of_ringEquiv (.ofBijective (ResidueField.map (π.comp (algebraMap O _))) ⟨RingHom.injective _, residue_surjective.forall.2 (su.forall.2 fun r => ?_)⟩)
    obtain ⟨c, m⟩ : ∃ c, r - algebraMap O _ c ∈ maximalIdeal _ := ⟨_, Ser.sub_const_mem_max r⟩
    exact ⟨residue _ c, by rw [ResidueField.map_residue, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, RingHom.comp_apply, ← map_sub]; exact map_nonunit π _ m⟩
  obtain ⟨_, v, hz⟩ : ∃ _ : Algebra X κ, IsVersal X S (ρ.base κ) {g | ∃ v, Wild v ∧ g ∈ Dec v} ∧ ∀ r, algebraMap X κ (π r) = 0 ↔ r ∈ z := by
    obtain ⟨_, -, f, _, hf⟩ := fac p su (k.trans_le w.2)
    let := f.toAlgebra
    let a := ((algebraMap _ κ).comp f).toAlgebra
    have := IsScalarTower.of_algebraMap_eq' (R := X) (S := 𝒰 O D.K n ⧸ z) (A := κ) rfl
    have : IsLocalHom (algebraMap X (𝒰 O D.K n ⧸ z)) := ‹IsLocalHom f›
    have E (r) : algebraMap X κ (π r) = algebraMap _ κ (Ideal.Quotient.mk z r) := congrArg (algebraMap (𝒰 O D.K n ⧸ z) κ) (hf r)
    rw [quotRep_eq (ρ.base κ) fun g i l => by rw [Pi.one_apply, one_mul, RingHom.comp_apply, ← E, ← eq]; rfl] at v
    exact ⟨a, (isVersal_extend (M.rep.base κ) (𝒰 O D.K n ⧸ z)).1 v, fun r => by rw [E, map_eq_zero_iff _ inj, Ideal.Quotient.eq_zero_iff_mem]⟩
  have ex (η : {η : D.K.G → ℤ_[p] // Tame S η}) : ∃ d : Derivation ℤ X X, (∀ c, d (π (algebraMap O _ c)) = 0) ∧
      ∀ g i l, d (ρ g i l) = π.comp ((algebraMap O _).comp (padicIntHom p O)) (η.1 g) * (π u * ρ g i l) := by
    obtain ⟨d, m, hd⟩ := tw (padicIntHom p O ∘ η.1) ⟨by simp [η.2.1.1], fun g m => by simp [η.2.1.2 g m]⟩ fun v w g m => by simp [η.2.2 v w g m]
    obtain ⟨δ, mul, c, h⟩ := der d m
    refine ⟨.mk' δ.toIntLinearMap mul, c, fun g i l => ?_⟩
    change δ _ = _
    rw [eq, h _ _ (hd g i l), Algebra.smul_def, π.map_mul, π.map_mul]; rfl
  choose d c hd using ex
  exact M.versalConsequences_of_versal su eq hS.1 dp v k ((sm 𝔰 cl).mono w.1 w.2 w.3) (fun r => (hz r).2)
    (M.versal hS.1 dp v d _ (fun m => u0 (Ideal.comap_mono cl.le (w.3 ((hz u).1 m)))) hd) c

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas

namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}
  (e : C.k' = 0)
include e

theorem not_easy (dp : S.IsDeep) (hS : S.Large) [𝔮.IsPrime] (l : sums O C b S ≤ 𝔮) (ch : (p : 𝒰 O D.K n) ∉ 𝔮) (h₀ : 0 < corank C S 𝔮 0) (h₁ : 0 < corank C S 𝔮 1)
    (q : 𝔭.IsPrime) (l' : 𝔮 ≤ 𝔭) : ¬ Easy C S 𝔭 := FaceLemmas.sums_not_easy e l ch h₀ h₁ q l'

theorem Seed.simple (dp : S.IsDeep) (hS : S.Large) (h : Seed b 𝔶 S 𝔰) : Simple C S (sum C 𝔰) := FaceLemmas.sums_seed e h

theorem fair_of_isVersal (y : IsBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ 𝔰 z, Clear (C.c + b) 𝔶 S 𝔰 → Btw (sums O C (C.c + b) S) z (sum C 𝔰) →
    ∀ (κ : Type) [Field κ] [CharP κ p] [Algebra (𝒰 O D.K n ⧸ z) κ], Function.Injective (algebraMap (𝒰 O D.K n ⧸ z) κ) →
    IsVersal (𝒰 O D.K n ⧸ z) S (quotRep C ((algebraMap _ κ).comp (Ideal.Quotient.mk z)) 1) {g | ∃ v, Wild v ∧ g ∈ Dec v} → VersalConsequences C (C.c + b) S z := FaceLemmas.fair_of_isVersal_sums e y b

end ArtinAllFields.EF.RankInduction₂.Purity₃
