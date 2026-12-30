import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.NewtonInterpolation
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Polynomial Act

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] (κ : G →* Circle) (J : Type) [Fintype J]

def lens : Act G (Sph J) where
  act g := rot fun _ => κ g
  one y := by simp [rot]
  mul g h y := by simp [rot, mul_assoc]
  cont := cont_rot (fun _ => (continuous_of_discreteTopology (f := κ)).fst') continuous_snd

theorem lens_frame : (lens κ J).IsFrame κ (.id _) := fun _ _ => rfl

def pt : Act Unit Unit := ⟨fun _ _ => (), fun _ => rfl, fun _ _ _ => rfl, continuous_const⟩

abbrev cp := pb pt fun _ : J => 1

theorem isFrame_cp_snd : (cp J).IsFrame Prod.snd .snd := fun _ _ => by ext; simp [pb, rot]

theorem map_aeval_int {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (f : ℤ[X]) : φ (aeval x f) = aeval (φ x) f :=
  (aeval_algHom_apply φ.toIntAlgHom x f).symm

theorem exists_restrict : ∃ φ : K (cp (J ⊕ J)).Orb →+* K (ComplexProjectiveSpace J), φ ((cp _).line Prod.snd) = hopf J ∧
    ∀ ξ, ∃ g : ℤ[X], φ ξ = aeval (hopf J) g := by
  classical
  let S : Finset (J ⊕ J) := Finset.univ.map .inr
  obtain ⟨e, he⟩ := descend proj.continuous proj_surjective (fun v : Sph J => (face pt (fun _ => 1) S).π
    ⟨((), ⟨Sum.elim v.1 0, by simpa [dotProduct] using v.2⟩), by simp [S]⟩) (by
      have : Continuous fun v : Sph J => Sum.elim v.1 (0 : J → ℂ) :=
        continuous_pi (Sum.forall.2 ⟨cont_coord (.id _), fun _ => continuous_const⟩)
      exact (Act.π _).continuous.comp ((continuous_const.prodMk (this.subtype_mk _)).subtype_mk _)) fun v w h => by
      obtain ⟨t, ht⟩ := proj_eq_iff.1 h
      exact (π_eq _).2 ⟨(1, t), by ext (i | i) <;> simp [face, pb, rot, ht]⟩
  have h₁ : pull e (pull (incl pt _ S).map ((cp _).line Prod.snd)) = hopf J := by
    rw [(isFrame_cp_snd _).line, pull_lineBundleClass, pull_lineBundleClass]
    refine (ln_eq_ln_of_vecMulVec (e' := .id _) ⟨fun x => Matrix.fromRows (1 : Matrix J J ℂ) (0 : Matrix J J ℂ) * x.1, by fun_prop⟩
      (proj_surjective.forall.2 fun v => ?_)).trans (pull_id _)
    simp only [ContinuousMap.comp_apply, he]
    refine ⟨_, v, 1, one_ne_zero, rfl, rfl, ?_⟩
    ext (i | i) j <;> simp [incl, proj_val, Matrix.vecMulVec_apply]
  refine ⟨(pull e).comp (pull (incl pt _ S).map), h₁, fun ξ => ?_⟩
  obtain ⟨f, -, hf⟩ := newton pt (fun _ => 1) (fun _ => has_one) ξ S
  have : Unique pt.Orb := inferInstanceAs (Unique (Quotient _))
  obtain ⟨g, rfl⟩ := map_surjective (algebraMap ℤ _) (point (X := pt.Orb)).2 f
  rw [eval₂_map, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ _), ← aeval_def,
    show pt.line (1 : Unit →* Circle) = 1 from line_one, Finset.prod_const, Finset.card_map] at hf
  exact ⟨g, by simpa [h₁, hopf_pow, sub_eq_zero, map_aeval_int] using _root_.map_dvd (pull e) hf⟩

variable {κ J} {m : ℕ} [NeZero m] (hκ : ∀ t : Circle, t ^ m = 1 → ∃ g, κ g = t)
include hκ

theorem lens_gysin (f : ℤ[X]) (hf : aeval ((lens κ J).line κ) f = 0) :
    (cp J).line Prod.snd ^ m - 1 ∣ aeval ((cp J).line Prod.snd) f := by
  obtain ⟨h, hm⟩ := Has.pow ⟨_, _, _, isFrame_cp_snd J⟩ m
  obtain ⟨S, _, _, ρ, g, hs, hg, hρ, hd⟩ := h.gysin
  have hs' : Function.Surjective fun v => ρ (1, (), v) := hs.forall.2 fun s => by
    obtain ⟨t, ht⟩ : ∃ t : Circle, t ^ m = s.1⁻¹ := ⟨.exp (Complex.arg (s.1⁻¹ : Circle) / m), by
      rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (NeZero.ne _), Circle.exp_arg]⟩
    exact ⟨((cp J).act (1, t) s.2).2, ((hρ s (1, (cp J).act (1, t) s.2)).2 ⟨(1, t), by simp [ht]⟩).symm⟩
  obtain ⟨e, he⟩ := descend (by fun_prop) hs' _ (lens κ J).π.continuous fun v w h => by
    obtain ⟨t, ht⟩ := (hρ _ _).1 h
    obtain ⟨g, hg⟩ := hκ t.2 (by simpa using congrArg Prod.fst ht)
    exact (π_eq _).2 ⟨g, by simpa [pb, lens, hg] using congrArg (·.2.2) ht⟩
  have : pull g ((cp J).line Prod.snd) = pull e ((lens κ J).line κ) := by
    rw [(isFrame_cp_snd J).line, (lens_frame κ J).line, pull_lineBundleClass, pull_lineBundleClass]
    refine congrArg ln (ContinuousMap.ext (hs'.forall.2 fun v => ?_))
    simp only [ContinuousMap.comp_apply, he, hg]; rfl
  rw [← hm]
  exact hd _ (by rw [map_aeval_int, this, ← map_aeval_int, hf, map_zero])

theorem lens_bound (M : ℕ) : ∃ (J : Type) (_ : Fintype J), ∀ f : ℤ[X], aeval ((lens κ J).line κ) f = 0 →
    ∃ g, (X - 1) ^ M ∣ f - (X ^ m - 1) * g := by
  obtain ⟨J, _, hJ⟩ := exists_faithful M
  obtain ⟨φ, h₁, h₂⟩ := exists_restrict J
  refine ⟨J ⊕ J, inferInstance, fun f hf => ?_⟩
  obtain ⟨ξ, hξ⟩ := lens_gysin hκ f hf
  obtain ⟨g, hg⟩ := h₂ ξ
  exact ⟨g, hJ _ (by simpa [map_aeval_int, h₁, hg, sub_eq_zero] using congrArg φ hξ)⟩

end ArtinAllFields.ComplexKTheory.IndexCongruence
