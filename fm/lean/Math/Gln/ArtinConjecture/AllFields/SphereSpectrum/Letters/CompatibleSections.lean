import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Subgroup
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.SphereSpectrum.LeadingCoefficient₂
open ArtinSoluble Fld BaseChange₃
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {B C : Type} [CommGroup B] [TopologicalSpace B] [IsFiniteZpModule p B]
  [CommGroup C] [TopologicalSpace C] [IsFiniteZpModule p C]
include hp

theorem exists_sec (f : B →* C) : ∃ σ : C → B, ContinuousOn σ f.range ∧ ∀ y ∈ f.range, f (σ y) = y := by
  classical
  have : IsFiniteZpModule p f.range := .subgroup _ (isCompact_range (IsFiniteZpModule.continuous f)).isClosed
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_continuous_section ⟨f.rangeRestrict, IsFiniteZpModule.continuous _⟩ f.rangeRestrict_surjective
  exact ⟨fun y => if h : y ∈ f.range then s ⟨y, h⟩ else 1, continuousOn_iff_continuous_restrict.2 (s.continuous.congr fun y => by symm; exact dif_pos y.2),
    fun y h => by simp only [dif_pos h]; exact congrArg Subtype.val (hs ⟨y, h⟩)⟩

theorem exists_filtered {H : ℕ → Type} [∀ k, CommGroup (H k)] [∀ k, TopologicalSpace (H k)] [∀ k, IsFiniteZpModule p (H k)] (d : ∀ k, H k →* B) (a : B →* C)
    (o : IsOpen ((a.comp (d 0)).range : Set C)) (n : ℕ) (mono : ∀ m ≤ n, ∀ k ≤ m, (d k).range ≤ (d m).range) :
    ∃ Φ : C → B, ∀ k ≤ n, ContinuousOn Φ (a.comp (d k)).range ∧ ∀ c ∈ (a.comp (d k)).range, a (Φ c) = c ∧ Φ c ∈ (d k).range := by
  classical
  choose σ cσ hσ using fun k => exists_sec (a.comp (d k))
  have cd (k) := (IsFiniteZpModule.continuous (d k)).comp_continuousOn (cσ k)
  induction n with
  | zero => exact ⟨d 0 ∘ σ 0, by rintro _ ⟨⟩; exact ⟨cd 0, fun c h => ⟨hσ 0 c h, _, rfl⟩⟩⟩
  | succ n ih =>
    obtain ⟨Φ, h⟩ := ih fun m l => mono m (by omega)
    have le (k) (l : k ≤ n) : (a.comp (d k)).range ≤ (a.comp (d n)).range := by
      simpa only [MonoidHom.range_comp] using Subgroup.map_mono (f := a) (mono n (by omega) k l)
    have cl : IsClopen {c | c ∈ (a.comp (d n)).range} := OpenSubgroup.isClopen ⟨_, Subgroup.isOpen_mono (le 0 (by omega)) o⟩
    refine ⟨fun c => if c ∈ (a.comp (d n)).range then Φ c else d (n + 1) (σ _ c), fun k l => ?_⟩
    obtain l | rfl := Nat.le_succ_iff.1 l
    · exact ⟨(h k l).1.congr fun c m => if_pos (le k l m), fun c m => by simpa only [if_pos (le k l m)] using (h k l).2 c m⟩
    refine ⟨ContinuousOn.if (fun c m => by rw [cl.frontier_eq] at m; exact m.2.elim)
      ((h n le_rfl).1.mono fun c m => cl.1.closure_subset m.2) ((cd _).mono Set.inter_subset_left), fun c m => ?_⟩
    dsimp only; split_ifs with q
    exacts [((h n le_rfl).2 c q).imp_right (mono _ le_rfl n (by omega) ·), ⟨hσ _ c m, _, rfl⟩]

theorem pow_norm {F F₁ F₂ : Fld E} (S : F.Lev) (h₁ : F₁ ≤ F) (h₂ : F₂ ≤ F) {e : ℕ} (h : ∀ g ∈ F₁.G, g ^ e ∈ F₂.G) (a) :
    ∃ b, (S.above h₂).mapH S h₂ b = (S.above h₁).mapH S h₁ a ^ e := by
  obtain ⟨g, m, rfl⟩ := Lev.exists_prod_loc _ a
  refine ⟨∏ v, (S.above h₂).loc v.1.place (g v ^ e), ?_⟩
  rw [map_prod, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hv := (S.above h₁).mem_primes.1 v.2
  rw [(S.above h₁).levelNormHom_loc S h₁ hv (m v).2, (S.above h₂).levelNormHom_loc S h₂ hv (h _ (m v).2)]
  exact map_pow (S.locHom v.1.place) ⟨g v, (m v).1, h₁ (m v).2⟩ e

theorem exists_lifts {L : ℕ → Fld E} {S : (L 0).Lev} {ψ : (L 0).G → ℤ_[p]} {ψ' : ∀ k, (L k).G → ℤ_[p]} (h : ∀ k, IsLayer ψ k (ψ' k))
    (hψ : ψ ∈ S.homs ℤ_[p]) (hU : ∀ k, (S.above (h k).le).HasSplitArtinAndInjectiveUnits) (n : ℕ) : ∃ Φ : S.LevelClassGroup → S.H, ∀ k ≤ n,
    ∃ l : (S.above (h k).le).LevelClassGroup → (S.above (h k).le).H, Continuous l ∧ ∀ c : (S.above (h k).le).LevelClassGroup,
      Φ (Cl.map (K := (L 0).G) (L := (L k).G) (h k).le le_rfl c ^ p ^ (n - k)) = (S.above (h k).le).mapH S (h k).le (l c) ^ p ^ (n - k) ∧
      S.art ((S.above (h k).le).mapH S (h k).le (l c) ^ p ^ (n - k)) =
        S.art ((S.above (h k).le).mapH S (h k).le ((S.above (h k).le).sec c) ^ p ^ (n - k)) := by
  obtain ⟨d, hd⟩ : ∃ d : ∀ k, (S.above (h k).le).H →* S.H, ∀ k a, d k a = (S.above (h k).le).mapH S (h k).le a ^ p ^ (n - k) :=
    ⟨fun k => (powMonoidHom (p ^ (n - k))).comp ((S.above (h k).le).mapH S (h k).le).toMonoidHom, fun _ _ => rfl⟩
  obtain ⟨Φ, H⟩ := exists_filtered d S.art.toMonoidHom (Subgroup.isOpen_mono (by
      rintro _ ⟨c, rfl⟩
      refine ⟨S.sec c, (congrArg S.art (hd 0 _)).trans ?_⟩
      change S.art (S.mapH S le_rfl _ ^ _) = _
      simp [Lev.HasSplitArtinAndInjectiveUnits.artin_section (S := S) (hU 0)]) (IsFiniteZpModule.isOpen_range_pow S.LevelClassGroup n)) n (by
    rintro m l k l' _ ⟨a, rfl⟩
    obtain ⟨b, e⟩ := pow_norm S (h k).le (h m).le (e := p ^ (m - k)) (fun g hg => by
      lift g to (L 0).G using (h k).le hg
      obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hψ
      refine ((h m).mem_iff (g ^ _)).2 ?_
      rw [hf, map_pow, map_pow, toAdd_pow, ← hf, nsmul_eq_mul, Nat.cast_pow, ← pow_sub_mul_pow _ l']
      exact mul_dvd_mul_left _ (((h k).mem_iff g).1 hg)) a
    exact ⟨b, by rw [hd, hd, e, ← pow_mul, ← pow_add, show m - k + (n - m) = n - k by omega]⟩)
  refine ⟨Φ, fun k l => ?_⟩
  obtain ⟨σ, cσ, hσ⟩ := exists_sec (d k)
  have K (c) := (H k l).2 (S.art (d k ((S.above (h k).le).sec c))) ⟨_, rfl⟩
  refine ⟨fun c => σ (Φ (S.art (d k ((S.above (h k).le).sec c)))), cσ.comp_continuous ((H k l).1.comp_continuous
    (S.art.continuous.comp ((IsFiniteZpModule.continuous (d k)).comp (S.above (h k).le).sec.continuous)) fun c => ⟨_, rfl⟩) fun c => (K c).2, fun c => ?_⟩
  simp only [← hd, hσ _ (K c).2]
  refine ⟨congrArg Φ ?_, (K c).1⟩
  rw [hd, map_pow]
  exact congrArg (· ^ _) (((S.above (h k).le).art_mapH_eq_map_art S _ rfl _).trans (congrArg _ ((hU k).artin_section c))).symm

end ArtinAllFields.SphereSpectrum.LeadingCoefficient₂
