import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.ArtinSum

open NumberField Filter RamanujanSelberg Matrix
open AlgEquiv (restrictNormalHom)
open GeneralLinearForms.Local (lr Has PlaceOf)
open GeneralLinearForms.Main.Top
open scoped Classical ComplexConjugate ComplexOrder

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Maass
variable {K : Type} [Field K] [NumberField K] {d : ℕ}

theorem eq_one (U : ComplexUnitaryGroup₂ d) (h : U.val.trace = d) : U.val = 1 := by
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  simp [sub_mul, mul_sub, show U.valᴴ * U.val = 1 from U.2.1, h]

theorem conjugation (E : IntermediateField K (AlgebraicClosure K)) [IsGalois K E] (σ : Gal(E/K)) (ι : E →+* ℂ) (h : ∀ z, ι (σ z) = conj (ι z)) :
    ∃ (τ : GaloisGroup K) (j : AlgebraicClosure K →+* ℂ), (∀ z, j (τ z) = conj (j z)) ∧ restrictNormalHom E τ = σ := by
  let j := ComplexEmbedding.lift (AlgebraicClosure K) ι
  have e (z : E) : j (algebraMap E _ z) = ι z := ComplexEmbedding.lift_algebraMap_apply ..
  obtain ⟨τ, k⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K) j (ComplexEmbedding.conjugate j)
    (RingHom.ext fun x => (e (algebraMap K E x)).trans (((congrArg ι (σ.commutes x)).symm.trans (h _)).trans (congrArg conj (e _).symm)))
  have k z : j (τ.symm z) = conj (j z) := congrFun (congrArg DFunLike.coe k) z
  exact ⟨τ.symm, j, k, AlgEquiv.ext fun z => ι.injective (by rw [h, ← e, ← e, ← k]; exact congrArg j (AlgEquiv.restrictNormal_commutes ..))⟩

theorem core (A : IsobaricSumProperties K) (ar : ∀ r : Artin K, ∃ P, r.Gives P) {R B} {f : Form K} {β} {r : GaloisGroup K →ₜ* GL (Fin d) ℂ} (h : MainTheorems₃.Attached R B f β r)
    (s : ∀ᶠ v in cofinite, Sat v f.φ (β v)) : ∃ (π : CuspidalRep K) (r₀ : Artin K), π.n = d ∧ r₀.Gives {π} ∧ Has (Isobaric.toIsobaricSumUnshifted {π}) β ∧ lr β = π.roots ∧
      (∀ v a, Sat v f.φ a → π.conductor v = 0 ∧ π.roots v = a) ∧
      ((∀ σ (ι : AlgebraicClosure K →+* ℂ), (∀ z, ι (σ z) = conj (ι z)) → r σ = 1 ∨ r σ = -1) → r₀.IsEven) := by
  obtain ⟨E, _, _, ρ, tr, fit⟩ := MainTheorems₃.factor r h.1
  obtain ⟨P, g⟩ := ar ⟨E, d, ρ⟩
  have e := Artin.fits_eq (Artin.Exact.fits A g.unramified) ((fit.and s).mono fun v k => k.1 _ (h.2.2.1 v _ k.2))
  have one v a (k : Sat v f.φ a) : RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, fun _ => f, 0⟩ v a := ⟨fun _ => a, fun _ => k, by simp⟩
  obtain ⟨c, -, l, sat⟩ := A.max P _ β ⟨fun _ => rfl, s.mono fun v => one v _⟩ e
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 c.symm
  refine ⟨π, _, by simpa [Isobaric.rank] using g.rank, g, ⟨(A.has _).1.1, ((A.has _).1.2.and e).mono fun v k => k.2 ▸ k.1⟩, l.trans (funext fun v => by simp [Isobaric.roots]),
    fun v a k => by simpa [Satake, Isobaric.roots, Isobaric.conductor] using sat v a (one v a k), fun ev σ ι k => ?_⟩
  obtain ⟨τ, j, o, rfl⟩ := conjugation E σ ι k
  refine (ev τ j o).imp (fun x => eq_one _ ((tr τ).trans (by simp [x]))) fun x => neg_eq_iff_eq_neg.1 (eq_one (-ρ (restrictNormalHom E τ)) ?_)
  exact (trace_neg _).trans ((congrArg _ (tr τ)).trans (by simp [x]))

theorem artinType (F : FormProperties K) (L : CuspidalRepLevelProperties K) (A : IsobaricSumProperties K) (ar : ∀ r : Artin K, ∃ P, r.Gives P) {R B} (ha : MainTheorems₃.HasArtin R B K) (π : CuspidalRep K)
    (h : ∀ τ, π.exponents τ = Multiset.replicate π.n 0) : ∃ r : Artin K, r.Gives {π} := by
  have s : ∀ᶠ v in cofinite, Sat v π.form.φ (π.roots v) := (L.invariants π).unramified.mono fun v k => (L.sat ..).2 ⟨k.1, rfl⟩
  obtain ⟨r, hr⟩ := ha π.form (eventually_cofinite.1 s).toFinset π.roots (fun v k => by simpa using k) fun τ => h τ ▸ F.inf π τ
  obtain ⟨π', r₀, -, g, -, -, sat, -⟩ := core A ar hr s
  exact ⟨r₀, A.foundations.unique {π'} {π} (s.mono fun v k => by simpa [Isobaric.roots] using (sat v _ k).2) ▸ g⟩

theorem prime {p : ℕ} {v : Pl ℚ} (h : q v = p) : p.Prime :=
  have ⟨_, a, b⟩ := s_ClassicalHecke_St_q3a.2.1 v
  Nat.cast_injective (R := ℝ) (b.symm.trans h) ▸ a

theorem mem {p : ℕ} {v : Pl ℚ} (h : q v = p) (N : ℕ) : (N : 𝓞 ℚ) ∈ v.asIdeal ↔ p ∣ N := s_ClassicalHecke_St_q3a.2.2 v p (prime h) h N

theorem place_eq {p : ℕ} {v w : Pl ℚ} (h : q v = p) (k : q w = p) : w = v := Proofs₂.EigenvaluesFromEigenform.uniq s_ClassicalHecke_St_q3 p (prime h) v w h k

theorem away {N : ℕ} (h : N ≠ 0) : ∀ᶠ v : Pl ℚ in cofinite, (N : 𝓞 ℚ) ∉ v.asIdeal :=
  have ⟨S, k⟩ := s_ClassicalMaassForms_St_fS N h
  S.eventually_cofinite_notMem.mono fun v => mt (k v).1.2

variable (A : IsobaricSumProperties ℚ) (ar : ∀ r : Artin ℚ, ∃ P, r.Gives P) {R : Local.Family} {B : Twisted.ArchFamily}
include A ar

theorem least (le : MainTheorems₃.LeastEigenvalueAtLevel R B) : LeastEigenvalue := fun m N χ l φ h Δ => by
  obtain ⟨-, f, β, r, s, hr, he⟩ := le m N χ l φ h Δ
  obtain ⟨π, r₀, n, g, -, -, sat, -⟩ := core A ar hr ((away h.2.1.2.1).mono s)
  refine ⟨π, r₀, n, g, fun p v x y => ?_⟩
  obtain ⟨a, b⟩ := sat v _ (s v (mt (mem x N).1 y))
  refine ⟨a, fun c k => ?_⟩
  obtain ⟨w, z, o⟩ := he p c (prime x) k
  rwa [b, place_eq z x]

theorem quarter [RankinSelbergDefinitions.AdeleTopologyProperties ℚ] (eq : EpsilonFactors₂.Equal ℚ R) (qu : MainTheorems₃.QuarterAtLevel R B) : Quarter := fun N χ l φ h Δ => by
  obtain ⟨f, β, r, T, hr, -, ev, bd, -⟩ := qu N χ l φ h Δ
  obtain ⟨π, r₀, n, g, has, e, sat, even⟩ := core A ar hr ((away h.2.1.2.1).mono fun v k => (T.sat _ v rfl (mt (mem rfl N).2 k)).1)
  refine ⟨π, r₀, n, g, even ev, fun p v x => ⟨?_, fun y => ?_, fun y c k => e ▸ T.level p v c x y k⟩⟩
  · let p' : Nat.Primes := ⟨p, prime x⟩
    obtain ⟨w, k⟩ := Local.PlaceOfEmbedding₆.place (p := p') (Rat.castHom _)
    obtain rfl : w = v := place_eq x (congrArg _ ((Nat.prime_dvd_prime_iff_eq (prime rfl) p'.2).1 ((mem rfl p).1 (EpsilonFactors₂.CondK.mem_place k))))
    have := bd p' _ w k
    rw [← (eq _ _ has p' _ w k).2, (A.eps _ w).1] at this
    simpa [Isobaric.conductor] using this
  · rw [(sat v _ (T.sat p v x y).1).2]
    exact ⟨(T.sat p v x y).2, T.hecke p v x y⟩

end Maass

theorem s_maass : St_maass := fun S ar =>
  have := s_Ra_adelesLocallyCompact ℚ
  have ar (F : Type) [Field F] [NumberField F] (r : Artin F) : ∃ P, r.Gives P := (ar F r).imp fun _ h => h.1
  have x := MainTheorems₃.extras S.t
  ⟨⟨Maass.quarter (S.sum ℚ) (ar ℚ) (x.1.2.exponent _ ℚ S.par.parameters.1) (x.2.level.2 _ _ S.par), Maass.least (S.sum ℚ) (ar ℚ) S.par.quarter⟩,
    fun F _ _ => Maass.artinType (S.form F) (S.level F) (S.sum F) (ar F) (S.par.artinType F)⟩

end GeneralLinearForms.MainStatements₂
