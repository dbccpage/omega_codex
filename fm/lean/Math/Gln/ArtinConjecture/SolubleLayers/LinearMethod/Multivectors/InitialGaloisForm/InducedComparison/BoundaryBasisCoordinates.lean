import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.CommutatorForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
open Filter Topology IsLocalRing
open CharacterCase (val_sum_single)
variable {p : ℕ} [Fact p.Prime] {G Λ F Γ α : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [PComplete p Λ] [NormedField F] [NormedAlgebra ℚ_[p] F] [CompleteSpace F] [IsUltrametricDist F] {E : Edge p G} (ι : Λ →+* F)

def Has (x : E.𝔸 Λ) (f : Chars G F → F) : Prop := x.IsOver ∧ ∀ᶠ χ in E.near F, E.val ι x χ = f χ

def HasChain₂ (c : Γ →₀ E.𝔸 Λ) (f : Chars G F → Γ →₀ F) : Prop :=
  ∃ (α : Type) (s : Finset α) (g : α → Γ) (x : α → _) (y : α → _), (∀ a, Has ι (x a) (y a)) ∧ c = ∑ a ∈ s, .single (g a) (x a) ∧
    f = fun χ => ∑ a ∈ s, .single (g a) (y a χ)

def chainAt (c : Γ →₀ E.𝔸 Λ) (χ : Chars G F) : Γ →₀ F := ∑ g ∈ c.support, .single g (E.val ι (c g) χ)

theorem hasC {c : Γ →₀ E.𝔸 Λ} (h : ∀ g, (c g).IsOver) : HasChain₂ ι c (chainAt ι c) :=
  ⟨Γ, c.support, id, c, fun g => E.val ι (c g), fun g => ⟨h g, .of_forall fun _ => rfl⟩, c.sum_single.symm, rfl⟩

theorem has_val {x : E.𝔸 Λ} (h : x.IsOver) : Has ι x (E.val ι x) := ⟨h, .of_forall fun _ => rfl⟩

variable {ι} {x y : E.𝔸 Λ} {f g : Chars G F → F}

theorem Has.eq (h : Has ι x f) (k : Has ι y g) (e : x = y) : ∀ᶠ χ in E.near F, f χ = g χ := by
  filter_upwards [h.2, k.2] with χ a b using by rw [← a, e, b]

theorem HasChain₂.mapDomain {c : Γ →₀ E.𝔸 Λ} {f} (h : HasChain₂ ι c f) (φ : Γ → α) : HasChain₂ ι (c.mapDomain φ) fun χ => (f χ).mapDomain φ := by
  obtain ⟨_, s, g, x, y, h, rfl, rfl⟩ := h
  exact ⟨_, s, φ ∘ g, x, y, h, by simp [Finsupp.mapDomain_finset_sum], by simp [Finsupp.mapDomain_finset_sum]⟩

variable (hι : IsPoint ι)
include hι

variable (E) in
theorem has_ev (a : Iwasawa Λ G) : Has ι (algebraMap _ (E.𝔸 Λ) a) fun χ => hι.evHom χ a :=
  ⟨Bdry.isOver_algebraMap a, (E.val_algebraMap hι).mono fun _ h => h a⟩

theorem has_one : Has ι (1 : E.𝔸 Λ) fun _ => 1 := by simpa only [map_one] using has_ev E hι 1

theorem Has.mul (h : Has ι x f) (k : Has ι y g) : Has ι (x * y) fun χ => f χ * g χ :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2, E.val_mul hι h.1 k.1] with χ a b c using by rw [c, a, b]⟩

theorem Has.sum {x : α → E.𝔸 Λ} {f : α → _} (s : Finset α) (h : ∀ a, Has ι (x a) (f a)) : Has ι (∑ a ∈ s, x a) fun χ => ∑ a ∈ s, f a χ :=
  ⟨(Bdry.dagger _ _).sum_mem fun a _ => (h a).1, by
    filter_upwards [s.eventually_all.2 fun a _ => (h a).2, E.val_sum hι s fun a _ => (h a).1] with χ a b using b.trans (s.sum_congr rfl a)⟩

theorem Has.prod {x : α → E.𝔸 Λ} {f : α → _} (s : Finset α) (h : ∀ a, Has ι (x a) (f a)) : Has ι (∏ a ∈ s, x a) fun χ => ∏ a ∈ s, f a χ :=
  ⟨(Bdry.dagger _ _).prod_mem fun a _ => (h a).1, by
    filter_upwards [s.eventually_all.2 fun a _ => (h a).2, E.val_prod hι s fun a _ => (h a).1] with χ a b using b.trans (s.prod_congr rfl a)⟩

theorem HasChain₂.val {c : Γ →₀ E.𝔸 Λ} {f} (h : HasChain₂ ι c f) {z : Γ → E.𝔸 Λ} {z' : Γ → _} (k : ∀ g, Has ι (z g) (z' g)) :
    Has ι (C.Gal.val c z) fun χ => C.Gal.val (f χ) (z' · χ) := by
  obtain ⟨_, s, g, x, y, h, rfl, rfl⟩ := h
  simp only [val_sum_single]
  exact .sum hι _ fun a => (h a).mul hι (k _)

theorem HasChain₂.app [Fintype α] [DecidableEq α] {c : α → Γ →₀ E.𝔸 Λ} {f : α → _} (h : ∀ i, HasChain₂ ι (c i) (f i)) {z : (α → Γ) → E.𝔸 Λ}
    {z' : (α → Γ) → _} (k : ∀ g, Has ι (z g) (z' g)) : Has ι (C.Gal.app z c) fun χ => C.Gal.app (z' · χ) (f · χ) := by
  choose β s g x y h a b using h
  have e {R : Type} [CommRing R] (z : (α → Γ) → R) (x : ∀ i, β i → R) : C.Gal.app z (fun i => ∑ a ∈ s i, .single (g i a) (x i a)) =
      ∑ a ∈ Fintype.piFinset s, (∏ i, x i (a i)) * z fun i => g i (a i) := by
    obtain ⟨f, e, k⟩ := C.Gal.exists_multilinear z
    rw [e, f.map_sum_finset]
    exact Finset.sum_congr rfl fun a _ => by rw [← k, ← smul_eq_mul, ← f.map_smul_univ]; simp
  simp only [funext a, b, e]
  exact .sum hι _ fun a => (Has.prod hι _ fun i => h i _).mul hι (k _)

theorem Has.map {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
    [PComplete p Λ'] {E' : Edge p G'} {φ} (k : E'.IsHom E φ) (j : Λ' →+* Λ) [IsLocalHom j] {x : E'.𝔸 Λ'} {f} (h : Has (ι.comp j) x f) :
    Has ι (Edge.map k j x) fun χ => f (χ.comp φ) :=
  ⟨Edge.isOver_map j k h.1, by filter_upwards [E'.val_map hι k j h.1, (k.tendsto (C := F)).eventually h.2] with χ a b using a.trans b⟩

theorem Has.twist [IsAdicComplete (maximalIdeal Λ) Λ] (h : Has ι x f) (η : G →* Λˣ) (hη) {χ₀ : Chars G F} (e : ∀ g, ι (η g) = χ₀ g) :
    Has ι (E.twist η hη x) fun χ => f (χ₀ * χ) :=
  ⟨E.isOver_twist η hη h.1, by filter_upwards [E.val_twist hι η hη χ₀ e h.1, (E.tendsto_mul χ₀).eventually h.2] with χ a b using a.trans b⟩

theorem continuous_of [TopologicalSpace α] {z : α → Λ} (h : ∀ n a, ∀ᶠ b in 𝓝 a, z b - z a ∈ maximalIdeal Λ ^ n) : Continuous fun a => ι (z a) := by
  obtain ⟨M, ρ, h0, h1, le⟩ := hι
  refine Metric.continuous_iff'.2 fun a ε e => ?_
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  exact (h n a).mono fun b m => by rw [dist_eq_norm, ← map_sub]; exact (le n _ m).trans_lt hn

variable (p) in
include p in
theorem exists_char (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) : ∃ χ₀ : Chars G F, ∀ g, ι (η g) = χ₀ g := by
  have c : Continuous fun g => ι (η g) := continuous_of hι fun n a => by
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p Λ) hη n
    filter_upwards [(U.isOpen.preimage (continuous_const_mul a⁻¹)).mem_nhds (x := a) (by simp)] with b m
    simpa [mul_sub] using Ideal.mul_mem_left _ (η a : Λ) (hU _ m)
  exact ⟨⟨(Units.map ι.toMonoidHom).comp η, Units.isEmbedding_val₀.continuous_iff.2 c⟩, fun _ => rfl⟩

open CharacterCase DL in
theorem coords [NormedAlgebra (PadicAlgCl p) F] {K : PField p} [FiniteDimensional ℚ_[p] K] {Fr : Blk.Frame K} {B : Blk.Bd Fr} {π} {j : Blk.Unr p →+* Λ}
    (H : Halves B E π j) (hj : ∀ a, ι (j a) = algebraMap (PadicAlgCl p) F a) :
    ∀ᶠ χ : Chars G F in E.near F, ∀ δ, δ = onUnits (χ.comp π) → Blk.Near B.c δ → ∀ z, Coc (χ.comp π) z →
      CharacterCase.cl δ z = ∑ σ, C.Gal.val (Tr.chainAt ι (H.c σ) χ) z • B.h δ σ := by
  classical
  have du (σ τ) := (Tr.Has.sum hι .univ fun l => (Tr.has_val ι (H.over_m τ l)).mul hι ((Tr.hasC ι (H.over_c σ)).val hι fun g => Tr.has_ev E hι (H.z l g))).eq
    (Tr.has_ev E hι (if σ = τ then 1 else 0)) ((H.dual σ τ).trans (by simp))
  simp only [← eventually_all] at du
  filter_upwards [du, H.val F ι hι hj] with χ du val δ e near z hz
  obtain ⟨V, hV⟩ := exists_isVal e
  obtain ⟨b, hb⟩ := B.basis near
  refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun σ _ => congrArg₂ _ ?_ (congrFun hb σ))
  obtain ⟨L, hL⟩ : ∃ L : Blk.H δ →ₗ[F] F, ∀ z, Coc (χ.comp π) z → L (CharacterCase.cl δ z) = C.Gal.val (Tr.chainAt ι (H.c σ) χ) z :=
    ⟨(∑ g : (H.c σ).support, E.val ι (H.c σ g) χ • LinearMap.proj ⟨g.1, H.comm σ g g.2⟩) ∘ₗ V, fun z hz => by
      rw [LinearMap.comp_apply, hV.val z hz, Tr.chainAt, val_sum_single, LinearMap.sum_apply]
      exact Finset.sum_coe_sort _ fun g => E.val ι (H.c σ g) χ * z g⟩
  rw [← hL z hz, show L = b.coord σ from b.ext fun τ => ?_]; rfl
  rw [b.coord_apply, b.repr_self, hb, ← val δ (fun _ => e ▸ rfl), hL]
  · refine .trans ?_ ((du σ τ).trans (by simp [-IsPoint.evHom_apply, Finsupp.single_apply, eq_comm]))
    simp only [C.Gal.val_eq, Finset.mul_sum, mul_left_comm, IsPoint.evHom_apply]; exact Finset.sum_comm
  have c (l) : IsContCocycle .. := H.memCocycleFam l
  refine ⟨continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_of (hι.isPoint_evHom χ) fun n a => ?_), fun g h => ?_⟩
  · filter_upwards [isCont_iff_of_finite.1 ((c l).cont.apply ()) n a] with g m
    simpa [ringJacobson_eq_maximalIdeal] using m
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : H.z l (g * h) = H.z l g + Iwasawa.of Λ (π g) * H.z l h := by simpa [Matrix.mulVec, locUniv] using congrFun ((c l).mul g h) ()
    rw [this, hι.ev_add, hι.ev_mul, ArtinSoluble.L.ev_of]; simp; ring

end ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
