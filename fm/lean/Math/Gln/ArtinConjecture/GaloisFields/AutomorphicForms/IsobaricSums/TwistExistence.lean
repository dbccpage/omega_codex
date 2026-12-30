import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.UniformPureSystems
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArtinGaloisProofs.AdmissiblePointExistence

section tw
variable {K : Type} [Field K] [NumberField K]

theorem tw_ex (f : RamanujanSelberg.Form K) (t : ℝ) : ∃ φ : RamanujanSelberg.G K f.n → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    ∀ᶠ v : RamanujanSelberg.Pl K in Filter.cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v φ
      (a.map fun z => (RamanujanSelberg.q v : ℂ) ^ ((t : ℂ) * Complex.I) * z) := by
  obtain ⟨φ, h1, h2⟩ := ArtinGaloisProofs.sm2_L1.twist_ex (X := (1 : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ)) continuous_const (fun _ => rfl)
    (fun _ => by simp) f t
  refine ⟨φ, h1, h2.mono fun v hv a ha => ?_⟩
  have := hv a ha
  simpa using this

def unitaryDetTwist (f : RamanujanSelberg.Form K) (t : ℝ) : RamanujanSelberg.Form K := ⟨f.n, f.pos, (tw_ex f t).choose, (tw_ex f t).choose_spec.1⟩

theorem eventually_satake_twist₂ (f : RamanujanSelberg.Form K) (t : ℝ) : ∀ᶠ v : RamanujanSelberg.Pl K in Filter.cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a →
    RamanujanSelberg.Sat v (unitaryDetTwist f t).φ (a.map fun z => (RamanujanSelberg.q v : ℂ) ^ ((t : ℂ) * Complex.I) * z) :=
  (tw_ex f t).choose_spec.2

theorem spherical_twist₂ (f : RamanujanSelberg.Form K) (t : ℝ) (hf : ArtinGalois.Aut.Sph f.φ) : ArtinGalois.Aut.Sph (unitaryDetTwist f t).φ := by
  filter_upwards [hf, eventually_satake_twist₂ f t] with v ⟨a, ha⟩ h
  exact ⟨_, h a ha⟩

theorem self_mem (f : RamanujanSelberg.Form K) (hf : ArtinGalois.Aut.Sph f.φ) : f.φ ∈ ArtinGalois.Aut.SatakeSpan f.φ :=
  Submodule.subset_span ⟨hf, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩

theorem ps_sum {ι : Type} (s : Finset ι) (m : ι → Multiset ℂ) (j : ℕ) :
    ArtinGalois.Pair.ps (∑ i ∈ s, m i) j = ∑ i ∈ s, ArtinGalois.Pair.ps (m i) j := by
  unfold ArtinGalois.Pair.ps
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

theorem ps_smul (m : Multiset ℂ) (c : ℂ) (j : ℕ) :
    ArtinGalois.Pair.ps (m.map fun z => c * z) j = c ^ j * ArtinGalois.Pair.ps m j := by
  unfold ArtinGalois.Pair.ps
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  exact Multiset.map_congr rfl fun z _ => by simp [mul_pow]

end tw

section pt
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K] [NumberField L]
  {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem roots_sat (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (h : ∃ a, RamanujanSelberg.Sat w f.φ a) : RamanujanSelberg.Sat w f.φ (ArtinGalois.PW.roots f w) := by
  unfold ArtinGalois.PW.roots
  rw [dif_pos h]
  exact h.choose_spec

theorem pt_ex (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) {r : ℕ} (c : ArtinGalois.AsaiFamilyMasses.Cf (ArtinGalois.PW.base T) r) (t : Fin c.1 → ℝ) :
    ∃ S, ArtinGalois.AutomorphicHeckeAnalysis.L8.IsPt c t S := by
  set f : Fin c.1 → RamanujanSelberg.Form k := fun a => (c.2.1 a).out.1 with hfdef
  have hf : ∀ a, ArtinGalois.Aut.Sph (f a).φ := fun a => (c.2.1 a).out.2.1
  let S : RamanujanSelberg.RealIsobaricSum k := ⟨c.1, fun a => unitaryDetTwist (f a) (-(t a)), fun _ => 0⟩
  refine ⟨S, ⟨fun _ => rfl, fun a => spherical_twist₂ _ _ (hf a)⟩, ?_, ?_⟩
  · exact c.2.2
  · have H : ∀ a, ∀ᶠ w : RamanujanSelberg.Pl k in Filter.cofinite, (∃ b, RamanujanSelberg.Sat w (f a).φ b) ∧ ∀ b, RamanujanSelberg.Sat w (f a).φ b →
        RamanujanSelberg.Sat w (unitaryDetTwist (f a) (-(t a))).φ (b.map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z) :=
      fun a => (hf a).and (eventually_satake_twist₂ _ _)
    filter_upwards [Filter.eventually_all.2 H] with w hw
    refine ⟨fun a => ⟨hf a, (f a).φ, self_mem _ (hf a), (f a).cusp.ne, (hw a).1⟩, ?_⟩
    refine ⟨∑ a, (((ArtinGalois.PW.roots (f a) w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z).map
      fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-(S.x a)) : ℝ) : ℂ)), ⟨fun a => (ArtinGalois.PW.roots (f a) w).map fun z =>
        (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z, fun a => ⟨(unitaryDetTwist (f a) (-(t a))).φ,
        self_mem _ (spherical_twist₂ _ _ (hf a)), (unitaryDetTwist (f a) (-(t a))).cusp.ne, (hw a).2 _ (roots_sat _ _ (hw a).1)⟩, rfl⟩, ?_⟩
    intro j _
    rw [ps_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : (((ArtinGalois.PW.roots (f a) w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z).map
        fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-(S.x a)) : ℝ) : ℂ)) =
        (ArtinGalois.PW.roots (f a) w).map fun z => (RamanujanSelberg.q w : ℂ) ^ (((-(t a) : ℝ) : ℂ) * Complex.I) * z := by
      simp [S]
    rw [e1, ps_smul, ← Complex.cpow_nat_mul]
    congr 2
    push_cast
    ring

end pt
end ArtinGaloisProofs.AdmissiblePointExistence
