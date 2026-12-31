import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Standard
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.HeckeRingFiniteness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing ArtinSoluble.CA RankInduction₂ RankInduction₂.Fr LValueAlgebra
open Pat (OO)
open Sh (fixedPrimes)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {O W R L : Type} [CommRing O] [Algebra ℤ_[p] O] [IsCoef p O] [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [CommRing R] [IsCNL R] [IsDomain R] [Algebra ℤ_[p] R] [FFinite p R] [Field L] {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Sh.Num F} {P : Gal.GPt F n R}
  {g : 𝕋 (OO W) F n →+* R} [IsLocalHom g] {𝔰 : Ideal R}

theorem has_comp {Y : ArtinAllFields.OperatorCalculus.Cx L} {ι : Type} {κ κ' : Type*} {a : κ → (Y ⟶ Y)} {θ} {h : ι → κ} {t j m} (s : Sh.Scal.Has a θ h t j m) (φ : κ' → κ) (h' : ι → κ') (t' : ι → L)
    (e : ∀ k, a (φ (h' k)) = a (h k)) (et : ∀ k, t k = t' k) : Sh.Scal.Has (fun k => a (φ k)) (fun k => θ (φ k)) h' t' j m :=
  let ⟨V, i, π, r, c, x, y⟩ := s; ⟨V, i, π, r, c, by simpa only [e, ← et], fun _ => y _⟩

theorem sc_of_has {f : 𝕋 (OO W) F n →+* L} (t : Tight 𝔣 𝔫 f) {θ} (h : ∀ d : ℕ, Sh.Scal.Has (𝔣.op (𝔣.ord 𝔫) f) θ (hk (V := fixedPrimes F) 𝔣 𝔫) (fun a => f (tv a))
    (Sh.top (n + 1) 𝔫.K - d) ((Sh.codim (n + 1) S).choose d)) {T} (c : Central 𝔫 T) : ActsByScalar₂ 𝔣 𝔫 f T (θ T) := fun d v m => by
  have := LValueAlgebra.fin 𝔣 𝔫 t.1 f d
  have e := t.2 _ le_rfl d
  rw [← t.eq le_rfl] at m
  split_ifs at e with le
  · have h := h (Sh.top (n + 1) 𝔫.K - d).toNat
    rw [Int.toNat_sub_of_le le, sub_sub_cancel] at h
    exact Sh.Scal.Has.acts (a := ρ 𝔣 𝔫 f) h e.le (central_comm c) v m
  · rw [Submodule.finrank_eq_zero.1 e] at m
    rw [(Submodule.mem_bot _).1 m, map_zero, smul_zero]

variable [Algebra O W] [Module.Finite O W] (𝒪 : OrdTh E O) (f1 : F.F1) (dp : S.IsDeep) (large : S.Large) (h : Sh.IsRep S P) (seed : Sh.IsSeedAt S P 𝔰)
  (of : (eig 𝔣 g).BelongsTo₂ P) (h0 : (p : R) ≠ 0) (ind : ∀ j, ∃ 𝔯 : Ideal R, 𝔯.IsPrime ∧ ⊥ ≤ 𝔯 ∧ 𝔯 ≤ 𝔰 ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j)
include 𝒪 f1 dp large h seed of h0 ind

set_option maxHeartbeats 800000

variable (𝔫) in
theorem exists_has : ∃ (L : Type) (_ : Field L) (u : R →+* L) (θ : _), RingHom.ker u = ⊥ ∧ ∀ d : ℕ,
    Sh.Scal.Has (𝔣.op (𝔣.ord 𝔫) (u.comp g)) θ (hk (V := fixedPrimes F) 𝔣 𝔫) (fun a => u.comp g (tv a)) (Sh.top (n + 1) 𝔫.K - d) ((Sh.codim (n + 1) S).choose d) := by
  obtain ⟨ν⟩ := NumberedRoots.nonempty_selfNumbering 𝔣 dp
  obtain ⟨_, _⟩ : ∃ _ : Algebra O ν.Λ, IsScalarTower O W ν.Λ := letI := ((algebraMap W ν.Λ).comp (algebraMap O W)).toAlgebra; ⟨this, .of_algebraMap_eq' rfl⟩
  obtain ⟨C, _, _, _, δ, f, s⟩ := exists_stand O ν f1 dp large h seed of
  obtain ⟨Q, -, _, e⟩ := Sh.ChartCharacters.below s.flat (maximalIdeal C) ⊥ bot_le
  obtain ⟨L, _, u, rfl⟩ := Sh.ChartCharacters.exists_field Q
  replace e : RingHom.ker (u.comp f) = ⊥ := e
  obtain ⟨_, _⟩ := ν.regular
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (OO ν.Λ)
  obtain ⟨on, ma⟩ := s.on 𝒪 f1
  obtain ⟨θ, H⟩ := s.atSeed.has 𝔫 𝒪 u (fun z => h0 (e.le (by rwa [RingHom.mem_ker, map_natCast]))) (on.eq_bot.le.trans bot_le) (s.interior h u (e ▸ ind)) (fixedPrimes F)
  obtain ⟨c, he, car⟩ := ν.exists_homotopyEquivalence_ord_ocx dp 𝔫 (f := u.comp (algebraMap _ C)) (g := (u.comp f).comp g) (by simp only [RingHom.comp_assoc, s.ov]) (s.atSeed.disc.map u)
  refine ⟨L, _, u.comp f, _, e, fun d => (has_comp (H d) (ν.push 𝔫) _ _ (fun a => ν.push_hecke 𝔫 _ ⊥ a.1.2.2 a.2) fun a => ?_).pull he car⟩
  rw [ma _ a.1.2.2, ← of.hecke _ a.1.2.2, Sh.SolutionCorrespondence.eig_coeff 𝔣 g ⟨a.1, tame a.1.2.2⟩]; rfl

theorem simple (rel : rel₀ _ n S ≤ RingHom.ker g) (poor : 𝔫.MultiplicitySumUpperBound ⊤ (eig 𝔣 g) ⊥) : Simple 𝔣 𝔫 (RingHom.ker g) := by
  obtain ⟨r, same⟩ := Sh.ChartCharacters.rich_and_mult_bot_eq_mult_top 𝔫 𝒪 f1 dp large h of seed bot_le h0 ind
  have pr := RingHom.ker_isPrime g
  have no := ParallelLoci.isNoetherianRing_quotient_ker_of_rich 𝔣 𝔫 g dp rel r
  have mult (Λ : Type) [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [Algebra ℤ_[p] Λ] (c : 𝕋 (OO W) F n →+* Λ) (l : IsLocalHom c) (e : RingHom.ker c = RingHom.ker g) :
      𝔫.MultiplicityLowerBound (eig 𝔣 c) ⊥ ∧ 𝔫.MultiplicitySumUpperBound ⊥ (eig 𝔣 c) ⊥ :=
    have : IsNoetherianRing (_ ⧸ RingHom.ker c) := e ▸ no
    ⟨fun 𝒜 s k => (r 𝒜 s k).trans (ParallelLoci.mult_le 𝔣 𝔫 g dp c e.ge s _ _), fun V a s =>
      (Finset.sum_le_sum fun k _ => (ParallelLoci.mult_le 𝔣 𝔫 c dp g e.le (.inl rfl) V k).trans (same V k).le).trans (poor V a s)⟩
  have tight {K : Type} [Field K] (f : 𝕋 (OO W) F n →+* K) (e : RingHom.ker f = RingHom.ker g) : Tight 𝔣 𝔫 f := by
    obtain ⟨Λ, _, _, _, _, c, l, su, k⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : IsDomain Λ) (_ : Algebra ℤ_[p] Λ) (c : 𝕋 (OO W) F n →+* Λ),
        IsLocalHom c ∧ Function.Surjective c ∧ RingHom.ker c = RingHom.ker g :=
      ⟨_ ⧸ RingHom.ker g, _, Ser.isCompleteNoetherianLocal_series_quotient pr.ne_top, inferInstance, ((Ideal.Quotient.mk _).comp (𝔣.x.comp (algebraMap _ _))).toAlgebra, _,
        .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
    obtain ⟨φ, rfl⟩ := LValueAlgebra.factor su (k.le.trans e.ge)
    have m := mult Λ c l k
    rw [← (eq_bot_iff (a := RingHom.ker φ)).2 (su.forall.2 fun _ z => k.ge (e.le z))] at m
    exact tight_of dp c φ m.1 (m.2 _ ample)
  refine ⟨dp, pr, rel, no, by rwa [RingHom.mem_ker, map_natCast], mult, fun K _ f e T c => ?_⟩
  obtain ⟨L, _, u, θ, k, H⟩ := exists_has 𝔫 𝒪 f1 dp large h seed of h0 ind
  replace k : RingHom.ker (u.comp g) = RingHom.ker g := congrArg (Ideal.comap g) k
  exact ((tight _ k).rigid (tight f e) (k.le.trans e.ge) c (sc_of_has (tight _ k) H c)).imp fun _ s d v m => s.2 d v ((part_eq 𝔣 𝔫 f).le m)

end ArtinAllFields.EF.MC.MainConjecturePropagation
