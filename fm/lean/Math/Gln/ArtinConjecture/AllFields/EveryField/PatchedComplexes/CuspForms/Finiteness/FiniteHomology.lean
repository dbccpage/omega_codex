import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.FiniteHomology
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Both
open Ch ArtinAllFields.Cx
variable {O : Type} [CommRing O] {n : ℤ}
variable {p N : ℕ} [Fact p.Prime] {K U V W : Type} [Field K] [NumberField K] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V] [AddCommGroup W] [Module O W]
  (X : Side p K) {𝒜 : Submodule O (GA K N → U)} {ℬ : Submodule O (GA K N → V)} {𝒞 : Submodule O (GA K N → W)} {𝔞 : Set (Pos K)} (two : 𝔞 = ∅ ∨ 𝔞 = .univ)

variable (𝔞) in
theorem valid (h : Left 𝒜) : (X.sys 𝒜 𝔞).Valid :=
  have v := X.valid_sys (S := ∅) (U := ⊤) (π := 𝒜) (A := 𝔞)
  ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun _ _ _ _ => le_rfl, v.null_anti, fun _ _ f m => h f m _, v.null_act⟩

include two in
theorem null_of {s} {f : GA K N → U} {g : GA K N → V} (h : ∀ a ∈ X.alive 𝔞 s, f a = 0) (z : f = 0 → g = 0) : ∀ a ∈ X.alive 𝔞 s, g a = 0 :=
  fun a m => congrFun (z (funext fun b => h b (by
    obtain rfl | rfl := two
    · simpa [Side.alive, Side.Allows] using m
    · exact fun _ _ => .inr (.inr trivial)))) a

include two in
theorem isSupp (T) : X.IsSupp T 𝔞 := by obtain rfl | rfl := two <;> exact fun _ m _ _ => m

variable {w : U →ₗ[O] V}

variable (𝔞) in
def mp (_ : IsCoefficientMap 𝒜 ℬ w) : (X.sys 𝒜 𝔞).Ch →ₗ[O] (X.sys ℬ 𝔞).Ch := Sys.map _ _ id (w ∘ ·)

include two

theorem mp_isMap (h : IsCoefficientMap 𝒜 ℬ w) : (X.sys 𝒜 𝔞).IsMap (X.sys ℬ 𝔞) id id (w ∘ ·) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => w.map_add .., fun _ _ _ => funext fun _ => w.map_smul ..⟩, fun _ _ _ _ _ => rfl, fun _ _ => h.mem,
    fun _ _ f _ z => by rw [List.map_id]; exact null_of X two (f := f) z fun e => by simp [e]⟩

theorem mp_of (h : IsCoefficientMap 𝒜 ℬ w) {s f} (m : f ∈ 𝒜) : mp X 𝔞 h (Sys.of _ s f) = Sys.of _ s (w ∘ f) := ((mp_isMap X two h).map_of m).trans (by rw [List.map_id])
theorem mp_hom (h : IsCoefficientMap 𝒜 ℬ w) : IsHom 0 (mp X 𝔞 h) := (mp_isMap X two h).isHom (valid X 𝔞 h.src) (valid X 𝔞 h.tgt)

theorem mp_ker_le (h : IsCoefficientMap 𝒜 ℬ w) {L : Submodule O _} (k : ∀ s, ∀ f ∈ 𝒜, w ∘ f = 0 → (X.sys 𝒜 𝔞).of s f ∈ L) : (mp X 𝔞 h).ker ≤ L := by
  rw [mp, (mp_isMap X two h).ker (valid X 𝔞 h.src) (valid X 𝔞 h.tgt), Submodule.span_le]
  rintro _ ⟨s, f, m, z, rfl⟩
  by_cases e : w ∘ f = 0
  · exact k s f m e
  · rw [Sys.of_null (by exact null_of X two (f := w ∘ f) z fun x => (e x).elim)]; exact L.zero_mem

theorem mp_inj (h : IsCoefficientMap 𝒜 ℬ w) (k : ∀ f ∈ 𝒜, w ∘ f = 0 → f = 0) : Injective (mp X 𝔞 h) :=
  LinearMap.ker_eq_bot.1 (le_bot_iff.1 (mp_ker_le X two h fun s f m e => by simp [k f m e]))

theorem mp_surj (h : IsCoefficientMap 𝒜 ℬ w) (k : ∀ g ∈ ℬ, ∃ f ∈ 𝒜, w ∘ f = g) : Surjective (mp X 𝔞 h) := fun x => show x ∈ (mp X 𝔞 h).range from
  Sys.Ch.ind (fun _ g m => (k g m).elim fun _ e => ⟨_, e.2 ▸ mp_of X two h e.1⟩) (fun _ _ => add_mem) x

theorem fin_of_bij (h : IsCoefficientMap 𝒜 ℬ w) (i : ∀ f ∈ 𝒜, w ∘ f = 0 → f = 0) (s : ∀ g ∈ ℬ, ∃ f ∈ 𝒜, w ∘ f = g) : HasFiniteHomology O (X.sys ℬ 𝔞).Ch n → HasFiniteHomology O (X.sys 𝒜 𝔞).Ch n := by
  rintro ⟨L, fg, k⟩
  let e := LinearEquiv.ofBijective _ ⟨mp_inj X two h i, mp_surj X two h s⟩
  refine ⟨_, fg.map e.symm.toLinearMap, fun z m dz => ?_⟩
  obtain ⟨y, m⟩ := (mp_surj X two h s).exists.1 (k (mp X 𝔞 h z) (by simpa using (mp_hom X two h).deg m) (by simp [(mp_hom X two h).comm, dz]))
  exact ⟨y, _, m, e.symm_apply_eq.2 (show _ = mp X 𝔞 h _ by simp [(mp_hom X two h).comm])⟩

theorem fin_coker [IsNoetherianRing O] {q : V →ₗ[O] W} (h : IsCoefficientMap 𝒜 ℬ w) (k : IsCoefficientMap ℬ 𝒞 q) (i : Injective w) (z : ∀ x, q (w x) = 0)
    (ex : ∀ g ∈ ℬ, q ∘ g = 0 → ∃ f ∈ 𝒜, w ∘ f = g) (s : ∀ g ∈ 𝒞, ∃ f ∈ ℬ, q ∘ f = g) :
    HasFiniteHomology O (X.sys 𝒜 𝔞).Ch (n - 1) → HasFiniteHomology O (X.sys ℬ 𝔞).Ch n → HasFiniteHomology O (X.sys 𝒞 𝔞).Ch n := by
  refine HasFiniteHomology.coker (valid X 𝔞 h.src).isDifferentialGraded₂ (valid X 𝔞 h.tgt).isDifferentialGraded₂ (valid X 𝔞 k.tgt).isDifferentialGraded₂ (mp_hom X two h) (mp_hom X two k)
    (mp_inj X two h fun f _ e => funext fun a => (map_eq_zero_iff w i).1 (congrFun e a)) (LinearMap.exact_iff.2 (le_antisymm ?_ ?_)) (mp_surj X two k s)
  · exact mp_ker_le X two k fun s g m e => (ex g m e).elim fun _ e => ⟨_, e.2 ▸ mp_of X two h e.1⟩
  · exact LinearMap.range_le_ker_iff.2 (Sys.hom_ext fun s _ f m => by
      rw [LinearMap.comp_apply, mp_of X two h m, mp_of X two k (h.mem f m), show q ∘ w ∘ f = 0 from funext fun _ => z _]; simp)

theorem fin_retract {ι : Type} [Fintype ι] {u : ι → U →ₗ[O] V} {w : ι → V →ₗ[O] U} (h : ∀ i, IsCoefficientMap 𝒜 ℬ (u i)) (k : ∀ i, IsCoefficientMap ℬ 𝒜 (w i)) (e : ∀ x, ∑ i, w i (u i x) = x) :
    HasFiniteHomology O (X.sys ℬ 𝔞).Ch n → HasFiniteHomology O (X.sys 𝒜 𝔞).Ch n := by
  rintro ⟨L, fg, hL⟩
  have e (z) : ∑ i, mp X 𝔞 (k i) (mp X 𝔞 (h i) z) = z := by
    refine Sys.Ch.ind (fun s f m => ?_) (fun x y a b => by simp [Finset.sum_add_distrib, a, b]) z
    simp only [fun i => mp_of X two (h i) (s := s) m, fun i => mp_of X two (k i) (s := s) ((h i).mem f m)]
    exact (map_sum ((X.sys 𝒜 𝔞).isCo_of.lin s).lm (fun i => ⟨_, (k i).mem _ ((h i).mem f m)⟩) .univ).symm.trans
      (congrArg (a₂ := f) (Sys.of _ s) (by rw [Submodule.coe_sum]; ext; simp [e]))
  refine ⟨⨆ i, L.map (mp X 𝔞 (k i)), Submodule.fg_iSup _ fun _ => fg.map _, fun z m dz => ?_⟩
  choose y my using fun i => hL (mp X 𝔞 (h i) z) (by simpa using (mp_hom X two (h i)).deg m) (by simp [(mp_hom X two (h i)).comm, dz])
  exact ⟨∑ i, mp X 𝔞 (k i) (y i), by
    simpa [e, fun i => (mp_hom X two (k i)).comm] using Submodule.sum_mem_iSup fun i => Submodule.mem_map_of_mem (f := mp X 𝔞 (k i)) (my i)⟩

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory.Both
