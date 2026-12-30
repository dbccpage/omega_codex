import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.GaloisCovers
import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.WeightOneLemmas
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import Gln.GaussianModel.LanglandsGroup.Group.Chebotarev
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.IdelicCharacters

noncomputable section
namespace UnramifiedPlaces
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Set Function Filter Topology MeasureTheory QuaternionForms QuaternionForms.Translations
open GaussianFoundations.Motives (GalQ)
open Maass.Legs (primesAbove)
open LanglandsGroupTheory (primeDegree)
open QuaternionForms.Cone.Forms (cubic)

variable {Λ : Lin} [World Λ] {Θ : Integers.Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z}
  {K : Type} [CField K] {α : Translations K GaussianFoundations.Flow.line} {φ : OpsIn K Λ} {E : Type} [Field E] [NumberField E]

theorem euler_cubic [IsCyclotomicExtension {3} ℚ E] {p : Nat.Primes} (n : ¬p.1 ∣ 3) (x : ℂ) :
    ∏ v ∈ primesAbove E p, (1 - (Cone.Forms.Eisenstein.char E).χ v.asIdeal * x ^ primeDegree v) =
      1 - (frobTrace cubic p.1 : ℂ) / (√(p.1 : ℝ) : ℝ) * x + x ^ 2 := by
  refine WeightOne.euler_identity _ _ _ LanglandsGroupTheory.primeDegree_pos p.2.one_lt _ (fun s => ?_) x
  have k := Cone.Forms.Eisenstein.factor (K := E) p.2 s
  rw [if_neg n] at k
  let F : Ideles.Place E → ℂ := fun v => (1 - (Cone.Forms.Eisenstein.char E).term (s - 1 / 2) v.asIdeal)⁻¹
  have a := (primesAbove E p).hasProd F
  have b := ((Equiv.subtypeEquivRight (fun v => Maass.Legs.mem_primesAbove (F := E) (p := p) (𝔭 := v))).hasProd_iff).2 k
  have c : ∏ v ∈ primesAbove E p, F v = _ := a.unique b
  rw [← c]
  refine Finset.prod_congr rfl fun v m => ?_
  rw [← LanglandsGroupTheory.pnorm_eq_pow m]
  rfl

theorem eventually_not_dvd : ∀ᶠ p : Nat.Primes in cofinite, ¬p.1 ∣ 3 :=
  ((Nat.Primes.coe_nat_injective.tendsto_cofinite.mono_right Nat.cofinite_eq_atTop.le).eventually_gt_atTop 3).mono
    fun _ l d => l.not_ge (Nat.le_of_dvd (by norm_num) d)

theorem isFrob_rational {p : Nat.Primes} {θ : Z} (h : LanglandsGroupTheory.IsFrobenius N p θ) {w : Ideles.Place ℚ} (m : w ∈ primesAbove ℚ p) :
    (LanglandsGroupTheory.Forms.rationalLabels N).IsFrob w ⟨θ, trivial⟩ := by
  refine ⟨.trans ?_ (LanglandsGroupTheory.Forms.real_eq_primeClass m), p, θ, m, h, ?_⟩
  · rw [← h.pos]; rfl
  · rw [LanglandsGroupTheory.Forms.primeDegree_rat, pow_one]

variable [Integers.Large Λ]

theorem represents_hecke (eq : LanglandsGroupTheory.Equipped Λ) (Θ : Integers.Theta Λ) (ψ : GaussianFoundations.Statement.Hecke E) :
    LanglandsGroupTheory.Represents Θ fun v : Ideles.Place E => {ψ.χ v.asIdeal} := by
  have c : LanglandsGroupTheory.Statement.IsCharacter fun v : Ideles.Place E => {SteinbergRankThree.Statement.charAt v (Automorphic.Rankin.idelic ψ)} := ⟨_, rfl⟩
  obtain ⟨O, copy⟩ := eq.exists_origin (‹Integers.Large Λ›).swaps
  have first := LanglandsGroupTheory.represents_character (LanglandsGroupTheory.hasClassFields_ground O.codes (Classical.arbitrary _)) c
  have here := (copy.inherits.reaches (LanglandsGroupTheory.reaches_self (P := fun _ _ Θ => LanglandsGroupTheory.Represents Θ _) first)).represents eq.hard Θ
  refine here.congr ?_
  filter_upwards [LanglandsGroupTheory.eventually_charAt (Automorphic.Rankin.idelic ψ), (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem] with v e n
  rw [e, Automorphic.Rankin.idelic_prime ψ n]

theorem exists_rep {γ : Ideles.Place ℚ → Multiset ℂ} (h : LanglandsGroupTheory.Represents Θ γ) (a : LanglandsGroupTheory.IsAbsolute N) :
    ∃ (d : ℕ) (ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), ∀ᶠ p in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ →
      ∃ w ∈ primesAbove ℚ p, (ρ θ).1.charpoly.roots = γ w := by
  obtain ⟨d, ρ, k⟩ := (h.absolute a).2 (LanglandsGroupTheory.Forms.rationalLabels N)
  let j : Z →ₜ* (LanglandsGroupTheory.Forms.rationalLabels N).group := ⟨(MonoidHom.id Z).codRestrict _ fun _ => trivial, continuous_id.subtype_mk _⟩
  refine ⟨d, ρ.comp j, (Maass.Legs.eventually_primesAbove.2 k).mono fun p k θ fr => ?_⟩
  have m := (LanglandsGroupTheory.Forms.mem_above_rat (p := p)).2 rfl
  exact ⟨_, m, k _ m _ (isFrob_rational fr m)⟩

theorem exists_induced_cubic [IsCyclotomicExtension {3} ℚ E] (a : LanglandsGroupTheory.IsAbsolute N)
    (h : LanglandsGroupTheory.Represents Θ fun v : Ideles.Place E => {(Cone.Forms.Eisenstein.char E).χ v.asIdeal}) :
    ∃ (d : ℕ) (ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), 0 < d ∧ ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ →
      ∀ z ∈ (ρ θ).1.charpoly.roots, z + z⁻¹ = (frobTrace cubic p.1 : ℂ) / (√(p.1 : ℝ) : ℝ) := by
  choose u ne sum using fun q : ℕ => WeightOne.exists_root ((frobTrace cubic q : ℂ) / (√(q : ℝ) : ℝ))
  have r : LanglandsGroupTheory.Represents Θ fun w : Ideles.Place ℚ => {u (Ideles.pnorm w), (u (Ideles.pnorm w))⁻¹} := by
    refine h.induce (eventually_not_dvd.mono fun p n w m => ⟨WeightOne.zero_notMem (ne _), fun x => ?_⟩)
    rw [WeightOne.prod_roots (ne _) (sum _), LanglandsGroupTheory.Forms.pnorm_of_mem m, ← euler_cubic (E := E) n x]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
  obtain ⟨d, ρ, k⟩ := exists_rep r a
  refine ⟨d, ρ, ?_, k.mono fun p k θ fr z m => ?_⟩
  · obtain ⟨p, k⟩ := k.exists
    obtain ⟨θ, fr⟩ := LanglandsGroupTheory.exists_frobenius N p
    obtain ⟨w, -, e⟩ := k θ fr
    exact WeightOne.pos_of_roots e
  · obtain ⟨w, n, e⟩ := k θ fr
    rw [e, LanglandsGroupTheory.Forms.pnorm_of_mem n] at m
    exact WeightOne.add_inv_of_mem (sum _) m

omit [Integers.Large Λ] in
theorem trace_eq_zero [IsCyclotomicExtension {3} ℚ E] (Γ : LanglandsGroupTheory.Labels N E) : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ →
    θ ∉ Γ.group → (frobTrace cubic p.1 : ℂ) / (√(p.1 : ℝ) : ℝ) = 0 := by
  have two : Γ.group.index = 2 := Γ.index.trans (Cone.Forms.Eisenstein.rank E)
  filter_upwards [Γ.cycles, eventually_not_dvd] with p c n θ fr out
  obtain ⟨g, -, c⟩ := c θ fr
  refine WeightOne.eq_zero_of_even (fun v m => ?_) (euler_cubic (E := E) n)
  obtain ⟨y, e, -⟩ := c ⟨v, m⟩
  exact WeightOne.even_of_mem two out (e ▸ y.2)

theorem exists_dihedral_of (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {3} ℚ E] (eq : LanglandsGroupTheory.Equipped Λ) (a : LanglandsGroupTheory.IsAbsolute N) :
    ∃ (d : ℕ) (ρ : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), 0 < d ∧ (∀ t, ρ (Z.real t) = 1) ∧ ∀ᶠ p : Nat.Primes in cofinite,
      ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → ∀ z ∈ (ρ θ).1.charpoly.roots, z + z⁻¹ = (frobTrace cubic p.1 : ℂ) / (√(p.1 : ℝ) : ℝ) := by
  have h := represents_hecke eq Θ (Cone.Forms.Eisenstein.char E)
  obtain ⟨d, ρ, pos, k⟩ := exists_induced_cubic a h
  obtain ⟨Γ⟩ := (h.absolute a).1
  have two : Γ.group.index = 2 := Γ.index.trans (Cone.Forms.Eisenstein.rank E)
  have ev : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → θ ∉ Γ.group → (ρ θ).1 + star (ρ θ).1 = 0 := by
    filter_upwards [k, trace_eq_zero Γ] with p k zero θ fr out
    rw [Cone.add_star_eq (ρ θ).2 (k θ fr), zero θ fr out, zero_smul]
  have all := WeightOne.add_star_of_dense two Γ.isOpen ρ (fun M _ _ _ _ γ C c h z => LanglandsGroupTheory.mem_of_frobenius N γ c h z) ev
  refine ⟨d, ρ, pos, fun t => ?_, k⟩
  have one := WeightOne.central_eq_one two ρ.toMonoidHom all (e := Z.real (t / 4)) fun z => Z.real_comm _ z
  have e : t = t / 4 + t / 4 + (t / 4 + t / 4) := by ring
  rw [e, Z.real_add, Z.real_add]
  exact one

theorem frobenius_of_isFrobenius {X : α.Extension Z} {ψ : OpsIn X.L Λ} (k : ψ.PresentsCover N X.β) {M : Type} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [CompactSpace M] [T2Space M] (f : Z →ₜ* M) (lie : Galois.NoSmallSubgroups M) {P : ℕ → M → Prop}
    (conj : ∀ p x y, IsConj x y → P p x → P p y) (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → P p.1 (f θ)) :
    X.Frobenius f P := by
  obtain ⟨κ, A, -⟩ := arithmetic_points k
  refine (eventually_primes (h.and (LanglandsGroupTheory.eventually_unramified N f lie))).mono fun p a hp => ?_
  obtain ⟨θ, fr⟩ := LanglandsGroupTheory.exists_frobenius N ⟨p, hp⟩
  have good := (a hp).1 θ fr
  obtain ⟨e, Ω, _, x, m, l⟩ := fr
  obtain ⟨o, ov⟩ := A.exists_place (some ⟨p, hp⟩)
  obtain ⟨one, τ, n, q, c⟩ := stabiliser_point (p := ⟨p, hp⟩) k f l ((a hp).2 x l) m e ov
  exact ⟨o, ov, one, τ, n, q, conj _ _ _ c good⟩

theorem gives_cubic (eq : LanglandsGroupTheory.Equipped Λ) (h : φ.PresentsCover Θ.cover α) : α.Gives (frobTrace cubic ·) := by
  obtain ⟨Z, N, a⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨E, _, _, _⟩ := WeightOne.exists_field
  obtain ⟨d, ρ, pos, real, k⟩ := exists_dihedral_of E eq a
  obtain ⟨X, ψ, pr⟩ := h.exists_extension N
  have := WeightOne.compactSpace_unitary d
  have fr : X.Frobenius ρ fun q g => ∀ z ∈ g.1.charpoly.roots, z + z⁻¹ = (frobTrace cubic q : ℂ) / (√(q : ℝ) : ℝ) := by
    refine frobenius_of_isFrobenius pr ρ Motives.Local.noSmall_unitary (fun p x y c P z m => P z ?_) k
    rwa [WeightOne.charpoly_of_isConj c] at m
  exact ⟨Z, X, d, ρ, pos, real, fr⟩

theorem hasSpin_none (eq : LanglandsGroupTheory.Equipped Λ) (h : φ.PresentsCover Θ.cover α) : α.HasSpin none :=
  have := h.integral
  Gives.hasSpin (gives_cubic eq h) Cone.Forms.weightTwo_cubic (.of_forall fun _ _ => rfl) nofun

theorem exists_tower (eq : LanglandsGroupTheory.Equipped Λ) (h : φ.PresentsCover Θ.cover α) : ∃ (T : α.Extension (.prod GalQ)) (κ : Measure (GaussianFoundations.Flow.prod GalQ)),
    Cone.Arithmetic T.β κ ∧ ∀ D μ, Cone.Splits κ D μ → Weil.IsTower (GaussianFoundations.Flow.snd GalQ) D μ := HasTower.tower h (hasTower eq Θ)

end UnramifiedPlaces
