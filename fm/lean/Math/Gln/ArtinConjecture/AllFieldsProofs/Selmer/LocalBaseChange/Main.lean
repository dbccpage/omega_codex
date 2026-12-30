import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FrameChange
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.SolutionMaps
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.UniversalProperty
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SolutionAlongLocalMap
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem isSol_map {R R' : Type} [CommRing R] [CommRing R'] [CA.IsCNL R] [CA.IsCNL R'] {S : F.Lev} {P : Sol F n R}
    (s : IsSol S P) (i : R →+* R') [IsLocalHom i] : IsSol S (P.map i) := by
  refine ⟨s.rep.map i inferInstance, fun v => (s.comp v).map i inferInstance, fun g h => by simp [s.unr g h], fun v => ?_,
    fun v k => by simpa using s.η_res v k, fun v h => by ext; simp [s.η_zero v h], fun v => DomainFamilyAlgebra.res_map i (s.j_res v), fun v g => ?_⟩
  · have k (a : R) (x : Mat n R) : i.mapMatrix (a • x) = i a • i.mapMatrix x := by ext; simp
    have := congrArg i.mapMatrix (s.chart v)
    simp only [map_add, map_one, map_sum, k, map_pow, map_sub, RingHom.mapMatrix_apply] at this
    simpa only [Sol.map_x, Sol.map_η] using this
  · simp only [Sol.map_x, Sol.map_j, Sol.map_c, ← Matrix.map_mul, s.frame]

theorem natCast_prime_eq_zero_kb : ((p : ℕ) : Kb p) = 0 := by
  rw [← map_natCast (PowerSeries.C (R := AlgebraicClosure (ZMod p))), CharP.cast_eq_zero, map_zero]

theorem map_eq_zero_of_norm_lt_one {E'' : PField p} (g : IntegerSubring₂ E'' →+* Kb p) {x : IntegerSubring₂ E''} (hx : ‖(x : PadicAlgCl p)‖ < 1) : g x = 0 := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (NeZero.ne ((p : ℕ) : PadicAlgCl p))) hx
  obtain ⟨d, e⟩ : ((p : ℕ) : IntegerSubring₂ E'') ∣ x ^ m := DomainFamilyAlgebra.dvd_iff.2 (by simpa using hm.le)
  have : g x ^ m = 0 := by rw [← map_pow, e, map_mul, map_natCast, natCast_prime_eq_zero_kb, zero_mul]
  exact eq_zero_of_pow_eq_zero this

def lInt (L : Dom E) (l : L.Pt) (E₂ : PField p) (h : ∀ a, l.f a ∈ E₂) : L →+* IntegerSubring₂ E₂ :=
  l.f.codRestrict (IntegerSubring₂ E₂) fun a => ⟨h a, l.le a⟩

theorem lInt_apply (L : Dom E) (l : L.Pt) (E₂ : PField p) (h : ∀ a, l.f a ∈ E₂) (a : L) :
    ((lInt L l E₂ h a : IntegerSubring₂ E₂) : PadicAlgCl p) = l.f a := rfl

theorem lInt_loc (L : Dom E) (l : L.Pt) (E₂ : PField p) (h : ∀ a, l.f a ∈ E₂) : IsLocalHom (lInt L l E₂ h) :=
  ⟨fun a u => by_contra fun na => IntegerSubring₂.not_isUnit.2 (by rw [lInt_apply]; exact l.lt a na) u⟩

theorem near_pt {y : Arc p n} (S : F.Lev) (L : Dom E) (c : Cmp F n L) (hc : ∀ v, IsLift (c v)) [ArtinSoluble.CA.IsCNL (U c S)]
    (l : L.Pt) (Q : Sol F n (PadicAlgCl p)) (hQ : Near S y Q) (hl : ∀ v g, Q.c v g = (c v g).map l.f) :
    ∃ β : U c S →+* PadicAlgCl p, IsPt l β ∧ (uSol c S).map β = Q ∧
      ∃ f : U c S →+* Kb p, IsPowerSeriesPoint y (uSol c S) f ∧ (∀ a ∈ maximalIdeal L, f (algebraMap L (U c S) a) = 0) ∧
        ∃ 𝔭 : Ideal (U c S), 𝔭.IsPrime ∧ 𝔭 ≤ RingHom.ker f ∧ 𝔭 ≤ RingHom.ker β := by
  classical
  obtain ⟨E', B, P, b, s, rfl, const, f0, hf0, hx, hη⟩ := hQ
  have := B.fd
  obtain ⟨E₂, -, fd₂, m₂⟩ := l.finite
  obtain ⟨B'', i, b'', loc, -, hb, hi, ext⟩ := DomainFamilyAlgebra.exists_enlarge (le_sup_left : E' ≤ E' ⊔ E₂) B b
  obtain ⟨f'', hf'', ef⟩ := ext f0 hf0
  have m₂' : ∀ a, l.f a ∈ E' ⊔ E₂ := fun a => (le_sup_right : E₂ ≤ E' ⊔ E₂) (m₂ a)
  obtain ⟨lI, hlI, lIloc⟩ : ∃ lI : L →+* IntegerSubring₂ (E' ⊔ E₂), (∀ a, (lI a : PadicAlgCl p) = l.f a) ∧ IsLocalHom lI :=
    ⟨_, lInt_apply L l _ m₂', lInt_loc L l _ m₂'⟩
  let _ : Algebra L B'' := ((algebraMap (IntegerSubring₂ (E' ⊔ E₂)) B'').comp lI).toAlgebra
  have hal : ∀ a, algebraMap L B'' a = algebraMap (IntegerSubring₂ (E' ⊔ E₂)) B'' (lI a) := fun a => rfl
  have : IsLocalHom (algebraMap L B'') := RingHom.isLocalHom_comp _ _
  have hcP : (P.map i).c = cmpMap (algebraMap L B'') c := by
    funext v g
    ext j k
    obtain ⟨t₀, ht₀⟩ := const v g j k
    obtain ⟨t, ht⟩ := hi t₀
    have e1 : (P.map i).c v g j k = algebraMap (IntegerSubring₂ (E' ⊔ E₂)) B'' t := by
      simp only [Sol.map_c, Matrix.map_apply, ← ht₀, ht]
    rw [e1]
    simp only [cmpMap, Matrix.map_apply, hal]
    congr 1
    apply Subtype.ext
    rw [hlI, ← b''.lin t, ← e1]
    simp only [Sol.map_c, Matrix.map_apply, hb]
    have := congrArg (fun M => M j k) (hl v g)
    simpa only [Sol.map_c, Matrix.map_apply] using this
  obtain ⟨φ, hφ, hφP, -⟩ := lift L c S (B := B'') (P.map i) (isSol_map s i) hcP
  have : IsLocalHom φ.toRingHom := ⟨fun a h => isUnit_of_map_unit φ a h⟩
  have hφP' : (uSol c S).map φ.toRingHom = P.map i := hφP
  have keyβ : (uSol c S).map (b''.f.comp φ.toRingHom) = P.map b.f := by
    rw [← sol_map_map, hφP', sol_map_map]
    congr 1
    funext a
    exact hb a
  have keyf : (uSol c S).map (f''.comp φ.toRingHom) = P.map f0 := by
    rw [← sol_map_map, hφP', sol_map_map]
    congr 1
    funext a
    exact ef a
  refine ⟨b''.f.comp φ.toRingHom, ⟨fun a => ?_, fun a => b''.le _, fun a na => b''.lt _ fun h => na (isUnit_of_map_unit φ a h)⟩,
    keyβ, f''.comp φ.toRingHom, ⟨inferInstance, fun g => ?_, fun v hv k => ?_⟩, fun a ha => ?_,
    RingHom.ker φ.toRingHom, RingHom.ker_isPrime _, fun a ha => ?_, fun a ha => ?_⟩
  · show b''.f (φ (algebraMap L (U c S) a)) = l.f a
    rw [φ.commutes, hal, b''.lin]
    exact hlI a
  · have := congrArg (fun P => Sol.x P g) keyf
    simp only [Sol.map_x] at this
    exact this.trans (hx g)
  · have := congrArg (fun P => Sol.η P v k) keyf
    simp only [Sol.map_η] at this
    exact this.trans (hη v hv k)
  · show f'' (φ (algebraMap L (U c S) a)) = 0
    rw [φ.commutes, hal]
    exact map_eq_zero_of_norm_lt_one (f''.comp (algebraMap (IntegerSubring₂ (E' ⊔ E₂)) B'')) (by rw [hlI]; exact l.lt a ((mem_maximalIdeal a).1 ha))
  · rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, ha, map_zero]
  · rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply, ha, map_zero]

end ArtinAllFieldsProofs.SolutionAlongLocalMap
