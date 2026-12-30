import Gln.ArtinConjecture.AllFields.Lifts.HeckeEigensystems.GaloisDefs
import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.TorusDecomposition
import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.RootsOfUnity
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Restriction.Retractions
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.GaloisLifts.FlatEigensystems.RamifiedClasses
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Gal
open LiftingRing (𝒴 pt)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S₁ S : F.Lev} {n : ℕ} {O Γ B D K κ : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing B] [IsCNL B] [Field K] {Pa : Patched E O} {b : LiftingRing.Base F}
  [CommRing D] [IsCNL D] [Field κ] [CharP κ p] [IsAlgClosed κ]

theorem root_one {R : Type} [CommRing R] [IsDomain R] (c : (p : R) = 0) {ζ : R} {a : ℕ} (h : ζ ^ p ^ a = 1) : ζ = 1 :=
  sub_eq_zero.1 (TwistRingValuations.root_mem (I := ⊥) c h)

theorem tors_one {R : Type} [CommRing R] [IsDomain R] (c : (p : R) = 0) (t : Γ →* R) {γ} (h : IsOfFinOrder γ) : t γ = 1 :=
  let ⟨a, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) h
  root_one c (a := a) (by rw [← map_pow, e, map_one])

open BaseChange₃.UnitsAndCharacters EnlargementTwists.Aux in
theorem loc_tors {v : F.Prime} {g} (t : g ∈ Tors v) : IsOfFinOrder (S.loc v.place g) := by
  have : IsOfFinOrder (S.incl v _) := (S.incl v).toMonoidHom.isOfFinOrder (LiftingRing.LiftRestriction.tors_lc t)
  rwa [← Ov.loc_eq] at this

theorem exists_slots (X : TwistRingValuations.Site b S n Γ B κ Pa) (hφ : X.φ = (frob ·.1)) (std : Std S₁ S b) :
    ∃ (m : ℕ) (V : Slots S₁ m X.δ), ∀ a, ∃ w : b.null, V.η a (tau w.1) = 1 ∧ (∀ g, S.toCl g ∈ TwistRingValuations.classesKilledByTypedTwists S → V.η a g = 0) ∧
      ∀ i {K : Type} [Field K] (x : Pt O Γ K), (p : K) = 0 → x (of O (X.δ (S.emb i (S.loc w.1.place (frob w.1))))) = x (of O (X.χ (S.toCl (frob w.1)))) →
        ∀ c, x (of O (V.χ a i c)) = x (of O (X.χ c)) := by
  classical
  obtain ⟨G, _, _, _, _, ⟨P⟩⟩ := X.exists_split
  rw [hφ] at P
  have sh (w : b.null) := b.shallow _ (b.null_le w.2)
  have ft {v : F.Prime} (s : ¬ Wild v ∧ ¬ Deep v) : IsOfFinOrder (S.toCl (tau v)) := LiftingRing.LiftRestriction.tors_toCl (LiftingRing.LiftRestriction.tau_tors s)
  have fin (c) : IsOfFinOrder (c / P.s (P.q c)) := by
    refine (Submonoid.closure_le (S := CommMonoid.torsion _)).2 ?_ (P.gen c)
    rintro _ (⟨a, h, rfl⟩ | ⟨v, rfl⟩)
    exacts [S.art.toMonoidHom.isOfFinOrder h.1, (ft v.2).inv]
  have eta (w : b.null) : ∃ η : F.G → ZMod p, (η ∈ S.homs (ZMod p) ∧ η (frob w.1) = 0 ∧ η (tau w.1) = 1) ∧ ∀ g, S.toCl g ∈ TwistRingValuations.classesKilledByTypedTwists S → η g = 0 := by
    obtain ⟨m, e, -⟩ := LiftingRing.LiftRestriction.Δ_spec (sh w).2
    have ne : m ≠ 0 := by rintro rfl; rw [pow_zero] at e; have := X.big _ w.2; omega
    obtain ⟨c, t, d, s⟩ := P.chr (Multiplicative (ZMod p)) (fun v => if v.1.1 = w.1 then (.ofAdd 1)⁻¹ else 1) fun v => by
      split_ifs with h <;> simp [*, ← ofAdd_nsmul]
    refine ⟨fun g => (c (S.toCl g)).toAdd, ⟨S.mem_homs_iff.2 ⟨c, fun _ => rfl⟩, (congrArg c (P.s_q w)).symm.trans (s _), ?_⟩, fun g => d _⟩
    have := t ⟨⟨w.1, X.null_mem w⟩, sh w⟩
    rw [if_pos rfl, map_inv, inv_inj] at this
    exact this
  have chi (w : b.null) (γ : Γ) : ∃ χ : S.LevelClassGroup →ₜ* Γ, (χ (S.toCl (frob w.1)) = γ ∧ χ (S.toCl (tau w.1)) = 1) ∧
      ∀ {K : Type} [Field K] (x : Pt O Γ K), (p : K) = 0 → x (of O γ) = x (of O (X.χ (S.toCl (frob w.1)))) → ∀ c, x (of O (χ c)) = x (of O (X.χ c)) := by
    obtain ⟨π, one, -⟩ := P.free w
    obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_zpow (p := p) (X.χ (S.toCl (frob w.1)) / γ)
    obtain ⟨χ, e⟩ : ∃ χ : S.LevelClassGroup →ₜ* Γ, ∀ c, χ c = X.χ (P.s (P.q c)) * f (π (P.q c)) := ⟨(X.χ.comp P.s * f.comp π).comp P.q, fun _ => rfl⟩
    simp only [map_inv, inv_eq_iff_eq_inv] at one
    refine ⟨χ, ⟨by rw [e, P.s_q w, one, map_inv, hf, inv_div, mul_div_cancel], ?_⟩, fun x z h c => ?_⟩
    · rw [e, show P.q _ = 1 from (P.q.toMonoidHom.isOfFinOrder (ft (sh w))).eq_one']; simp
    have cl : IsClosed (x.chr.ker : Set Γ) := by
      convert Fld.Lev.Sd.isClosed_ker (RingHom.ker x) using 2
      ext t
      simp only [MonoidHom.mem_ker, Units.ext_iff]
      exact map_eq_one_iff (RingHom.kerLift x) (RingHom.kerLift_injective x) (x := Ideal.Quotient.mk _ (of O t))
    have k (a : ℤ_[p]) : x.chr (f (.ofAdd a)) = 1 := PadicInt.denseRange_natCast.induction_on a (cl.preimage f.2) fun n => by
      rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, hf, map_div, show x.chr γ = x.chr _ from Units.ext h, div_self', one_pow]
    have t : x.chr (X.χ (c / P.s (P.q c))) = 1 := Units.ext (tors_one z ((Units.coeHom _).comp x.chr) (X.χ.toMonoidHom.isOfFinOrder (fin c)))
    rw [map_div, map_div, div_eq_one] at t
    exact congrArg Units.val (show x.chr (χ c) = x.chr (X.χ c) by rw [e, map_mul, t, mul_eq_left]; exact k _)
  choose η loc classesKilledByTypedTwists using eta
  choose χ at' eq using chi
  have big (w : b.null) : F.q < orderOf (S.loc w.1.place (tau w.1)) := by
    have t := LiftingRing.LiftRestriction.tau_tors (sh w)
    have fin := loc_tors (S := S) t
    obtain ⟨a, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) fin
    obtain ⟨k, -, o⟩ := (Nat.dvd_prime_pow hp.1).1 (orderOf_dvd_of_pow_eq_one e)
    obtain ⟨l, -, q⟩ := F.q_spec
    by_contra! le
    have z : S.loc w.1.place (tau w.1) ^ F.q = 1 := orderOf_dvd_iff_pow_eq_one.1 <| by
      rw [o, q] at le ⊢; exact (Nat.pow_dvd_pow_iff_pow_le_pow hp.1.pos).2 le
    exact one_ne_zero ((loc w).2.2.symm.trans (classesKilledByTypedTwists w _ ⟨_, ⟨fin, fun v _ _ => by rw [← map_pow, z, map_one]⟩, S.artin_loc (S.mem_primes.1 (X.null_mem w)) _ t.1⟩))
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty (Fin m ≃ b.null) := ⟨_, ⟨b.null.equivFin.symm⟩⟩
  refine ⟨m, ⟨fun a => (e a).1.place, fun a => frob (e a).1, fun a => tau (e a).1, fun a i => χ (e a) _, fun a => η (e a), fun a c h => by simpa using h,
    fun a => ⟨?_, std.fixed _ (e a).2⟩, fun u => ?_, fun _ => isFrob_frob _, fun _ => (isTau_tau (sh _).1).1, fun _ => big _, fun _ _ => at' .., fun _ => loc _⟩,
    fun a => ⟨e a, (loc _).2.2, classesKilledByTypedTwists _, fun i => eq _ _⟩⟩
  · simp [← S₁.mem_primes, std.primes]
  have : (∃ a, F.prime u = F.prime (e a).1.place) ↔ F.prime u ∈ b.null := ⟨fun ⟨a, h⟩ => by simp [h], fun h => ⟨e.symm ⟨_, h⟩, by simp⟩⟩
  rw [this, ← S.prime_mem_primes, ← S₁.prime_mem_primes, std.primes, Finset.mem_sdiff]
  have := fun h => X.null_mem ⟨F.prime u, h⟩
  tauto

end ArtinAllFields.GaloisLifts.FlatEigensystems.RamifiedClasses
