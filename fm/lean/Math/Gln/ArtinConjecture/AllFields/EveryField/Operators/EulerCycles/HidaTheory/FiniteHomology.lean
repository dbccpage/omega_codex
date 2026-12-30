import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.TorsionFreeComplex
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Ch ArtinAllFields.Cx
variable {O : Type} [CommRing O] {n : ℤ}

theorem HasFiniteHomology.exists_span [IsNoetherianRing O] {C : Type} [AddCommGroup C] [Module O C] [DifferentialGrading C] (f : HasFiniteHomology O C n) (h : IsDifferentialGraded O C) (z : cyc h n) :
    ∃ (k : ℕ) (g : Fin (k + 1) → cyc h n), g 0 = z ∧ ∀ x ∈ DifferentialGrading.X n, d x = 0 → ∃ (c : _ → O) (y : C), d y = x - ∑ j, c j • (g j).1 := by
  obtain ⟨H, _, _, _, c, -, ker⟩ := f.exists_hom h
  obtain ⟨k, g, hg⟩ := exists_gens c
  exact ⟨k, Fin.cons z g, rfl, fun x m e => (hg ⟨x, m, e⟩).elim fun u e => ⟨Fin.cons 0 u, by simpa [Fin.sum_univ_succ] using (ker _).1 e⟩⟩

theorem HasFiniteHomology.coker [IsNoetherianRing O] {A B C : Type} [AddCommGroup A] [Module O A] [DifferentialGrading A] [AddCommGroup B] [Module O B] [DifferentialGrading B] [AddCommGroup C] [Module O C] [DifferentialGrading C]
    (hA : IsDifferentialGraded O A) (hB : IsDifferentialGraded O B) (hC : IsDifferentialGraded O C) {i : A →ₗ[O] B} {q : B →ₗ[O] C} (hi : IsHom 0 i) (hq : IsHom 0 q) (inj : Injective i) (ex : Exact i q)
    (su : Surjective q) : HasFiniteHomology O A (n - 1) → HasFiniteHomology O B n → HasFiniteHomology O C n := by
  rintro ⟨L, fg, hL⟩ ⟨M, fg', hM⟩
  have := Module.Finite.iff_fg.2 (fg.map i)
  obtain ⟨k, g, hg⟩ := exists_gens ((dL hB).submoduleComap (L.map i))
  refine ⟨_, (fg'.map q).sup (Submodule.fg_span (Set.finite_range fun j => q (hB.part n (g j)))), fun z mz dz => ?_⟩
  obtain ⟨y, m, rfl⟩ : ∃ y ∈ DifferentialGrading.X n, q y = z := (su z).elim fun y k => ⟨_, hB.part_mem n y, by rw [hq.deg.map_part hB hC, k, add_zero, hC.part_self mz]⟩
  obtain ⟨a, ma, e⟩ : ∃ a ∈ DifferentialGrading.X (n - 1), i a = d y := ((ex (d y)).1 (by rwa [← hq.comm])).elim fun a k => ⟨_, hA.part_mem _ a, by
    rw [hi.deg.map_part hA hB, k, add_zero, hB.part_self (hB.d_mem m)]⟩
  obtain ⟨b, mb⟩ := hL a ma (inj (by rw [← hi.comm, e, hB.dd, map_zero]))
  let x : (L.map i).comap (dL hB) := ⟨y - i b, _, mb, show _ = d _ by simp [e, hi.comm]⟩
  obtain ⟨c, hc⟩ := hg x
  obtain ⟨u, mu⟩ := hM _ (hB.part_mem n (x - ∑ j, c j • g j).1) (by rw [hB.d_part, show d (x - ∑ j, c j • g j).1 = 0 from congrArg Subtype.val hc, map_zero])
  refine ⟨q u, Submodule.mem_sup.2 ⟨_, ⟨_, mu, rfl⟩, _, (Submodule.mem_span_range_iff_exists_fun O).2 ⟨c, rfl⟩, ?_⟩⟩
  simp [x, hB.part_self m, hq.deg.map_part hB hC n (i b), ex.apply_apply_eq_zero, hq.comm]; abel

variable {p N : ℕ} [Fact p.Prime] {K U V W : Type} [Field K] [NumberField K] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V] [AddCommGroup W] [Module O W]
  (X : Side p K) {𝒜 : Submodule O (GA K N → U)} {ℬ : Submodule O (GA K N → V)} {𝒞 : Submodule O (GA K N → W)}

variable (𝒜) in
def Left : Prop := ∀ f ∈ 𝒜, ∀ g, (fun a => f (g * a)) ∈ 𝒜

theorem Left.valid (h : Left 𝒜) : (X.sys 𝒜 ∅).Valid :=
  have v := X.valid_sys (S := ∅) (U := ⊤) (π := 𝒜) (A := ∅)
  ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun _ _ _ _ => le_rfl, v.null_anti, fun _ _ f m => h f m _, v.null_act⟩

theorem null_of {s} {f : GA K N → U} {g : GA K N → V} (h : ∀ a ∈ X.alive ∅ s, f a = 0) (z : f = 0 → g = 0) : ∀ a ∈ X.alive ∅ s, g a = 0 :=
  fun a m => congrFun (z (funext fun b => h b (by simpa [Side.alive, Side.Allows] using m))) a

variable (𝒜 ℬ) in
structure IsCoefficientMap (w : U →ₗ[O] V) : Prop where
  src : Left 𝒜
  tgt : Left ℬ
  mem : ∀ f ∈ 𝒜, w ∘ f ∈ ℬ

namespace IsCoefficientMap
variable {w : U →ₗ[O] V}

def map (_ : IsCoefficientMap 𝒜 ℬ w) : (X.sys 𝒜 ∅).Ch →ₗ[O] (X.sys ℬ ∅).Ch := Sys.map _ _ id (w ∘ ·)

theorem isMap (h : IsCoefficientMap 𝒜 ℬ w) : (X.sys 𝒜 ∅).IsMap (X.sys ℬ ∅) id id (w ∘ ·) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => w.map_add .., fun _ _ _ => funext fun _ => w.map_smul ..⟩, fun _ _ _ _ _ => rfl, fun _ _ => h.mem,
    fun _ _ f _ z => by rw [List.map_id]; exact null_of X (f := f) z fun e => by simp [e]⟩

theorem of (h : IsCoefficientMap 𝒜 ℬ w) {s f} (m : f ∈ 𝒜) : h.map X (Sys.of _ s f) = Sys.of _ s (w ∘ f) := ((h.isMap X).map_of m).trans (by rw [List.map_id])
theorem hom (h : IsCoefficientMap 𝒜 ℬ w) : IsHom 0 (h.map X) := (h.isMap X).isHom (h.src.valid X) (h.tgt.valid X)

theorem ker_le (h : IsCoefficientMap 𝒜 ℬ w) {L : Submodule O _} (k : ∀ s, ∀ f ∈ 𝒜, w ∘ f = 0 → (X.sys 𝒜 ∅).of s f ∈ L) : (h.map X).ker ≤ L := by
  rw [map, (h.isMap X).ker (h.src.valid X) (h.tgt.valid X), Submodule.span_le]
  rintro _ ⟨s, f, m, z, rfl⟩
  by_cases e : w ∘ f = 0
  · exact k s f m e
  · rw [Sys.of_null (by exact null_of X (f := w ∘ f) z fun x => (e x).elim)]; exact L.zero_mem

theorem inj (h : IsCoefficientMap 𝒜 ℬ w) (k : ∀ f ∈ 𝒜, w ∘ f = 0 → f = 0) : Injective (h.map X) :=
  LinearMap.ker_eq_bot.1 (le_bot_iff.1 (h.ker_le X fun s f m e => by simp [k f m e]))

theorem surj (h : IsCoefficientMap 𝒜 ℬ w) (k : ∀ g ∈ ℬ, ∃ f ∈ 𝒜, w ∘ f = g) : Surjective (h.map X) := fun x => show x ∈ (h.map X).range from
  Sys.Ch.ind (fun _ g m => (k g m).elim fun _ e => ⟨_, e.2 ▸ h.of X e.1⟩) (fun _ _ => add_mem) x

theorem fin_of_bij (h : IsCoefficientMap 𝒜 ℬ w) (i : ∀ f ∈ 𝒜, w ∘ f = 0 → f = 0) (s : ∀ g ∈ ℬ, ∃ f ∈ 𝒜, w ∘ f = g) : HasFiniteHomology O (X.sys ℬ ∅).Ch n → HasFiniteHomology O (X.sys 𝒜 ∅).Ch n := by
  rintro ⟨L, fg, k⟩
  let e := LinearEquiv.ofBijective _ ⟨h.inj X i, h.surj X s⟩
  refine ⟨_, fg.map e.symm.toLinearMap, fun z m dz => ?_⟩
  obtain ⟨y, m⟩ := (h.surj X s).exists.1 (k (h.map X z) (by simpa using (h.hom X).deg m) (by simp [(h.hom X).comm, dz]))
  exact ⟨y, _, m, e.symm_apply_eq.2 (show _ = h.map X _ by simp [(h.hom X).comm])⟩

theorem fin_coker [IsNoetherianRing O] {q : V →ₗ[O] W} (h : IsCoefficientMap 𝒜 ℬ w) (k : IsCoefficientMap ℬ 𝒞 q) (i : Injective w) (z : ∀ x, q (w x) = 0)
    (ex : ∀ g ∈ ℬ, q ∘ g = 0 → ∃ f ∈ 𝒜, w ∘ f = g) (s : ∀ g ∈ 𝒞, ∃ f ∈ ℬ, q ∘ f = g) :
    HasFiniteHomology O (X.sys 𝒜 ∅).Ch (n - 1) → HasFiniteHomology O (X.sys ℬ ∅).Ch n → HasFiniteHomology O (X.sys 𝒞 ∅).Ch n := by
  refine HasFiniteHomology.coker (h.src.valid X).isDifferentialGraded₂ (h.tgt.valid X).isDifferentialGraded₂ (k.tgt.valid X).isDifferentialGraded₂ (h.hom X) (k.hom X)
    (h.inj X fun f _ e => funext fun a => (map_eq_zero_iff w i).1 (congrFun e a)) (LinearMap.exact_iff.2 (le_antisymm ?_ ?_)) (k.surj X s)
  · exact k.ker_le X fun s g m e => (ex g m e).elim fun _ e => ⟨_, e.2 ▸ h.of X e.1⟩
  · exact LinearMap.range_le_ker_iff.2 (Sys.hom_ext fun s _ f m => by
      rw [LinearMap.comp_apply, h.of X m, k.of X (h.mem f m), show q ∘ w ∘ f = 0 from funext fun _ => z _]; simp)
end IsCoefficientMap

theorem fin_retract {ι : Type} [Fintype ι] {u : ι → U →ₗ[O] V} {w : ι → V →ₗ[O] U} (h : ∀ i, IsCoefficientMap 𝒜 ℬ (u i)) (k : ∀ i, IsCoefficientMap ℬ 𝒜 (w i)) (e : ∀ x, ∑ i, w i (u i x) = x) :
    HasFiniteHomology O (X.sys ℬ ∅).Ch n → HasFiniteHomology O (X.sys 𝒜 ∅).Ch n := by
  rintro ⟨L, fg, hL⟩
  have e (z) : ∑ i, (k i).map X ((h i).map X z) = z := by
    refine Sys.Ch.ind (fun s f m => ?_) (fun x y a b => by simp [Finset.sum_add_distrib, a, b]) z
    simp only [fun i => (h i).of X (s := s) m, fun i => (k i).of X (s := s) ((h i).mem f m)]
    exact (map_sum ((X.sys 𝒜 ∅).isCo_of.lin s).lm (fun i => ⟨_, (k i).mem _ ((h i).mem f m)⟩) .univ).symm.trans
      (congrArg (a₂ := f) (Sys.of _ s) (by rw [Submodule.coe_sum]; ext; simp [e]))
  refine ⟨⨆ i, L.map ((k i).map X), Submodule.fg_iSup _ fun _ => fg.map _, fun z m dz => ?_⟩
  choose y my using fun i => hL ((h i).map X z) (by simpa using ((h i).hom X).deg m) (by simp [((h i).hom X).comm, dz])
  exact ⟨∑ i, (k i).map X (y i), by
    simpa [e, fun i => ((k i).hom X).comm] using Submodule.sum_mem_iSup fun i => Submodule.mem_map_of_mem (f := (k i).map X) (my i)⟩

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
