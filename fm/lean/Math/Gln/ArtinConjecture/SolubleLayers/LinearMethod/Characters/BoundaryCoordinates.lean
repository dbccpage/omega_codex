import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryScales
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open Filter Topology Function
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

variable (K) in
abbrev resEmb (s : PadicAbsoluteGaloisGroup₂ p) : Emb p K := s.toAlgHom.comp K.val

def IsList.equiv (h : IsList K s) (t : Bool) : Fin a ≃ cmType K t :=
  .ofBijective (fun i => ⟨resEmb K (s t i), by simpa [cmType] using h.side t i⟩)
    ⟨fun i j e => congrArg Prod.snd (h.bij.1 (a₁ := (t, i)) (a₂ := (t, j)) (congrArg Subtype.val e)), fun ⟨σ, m⟩ => by
      obtain ⟨⟨b, i⟩, rfl⟩ := h.bij.2 σ
      obtain rfl : b = t := by simpa [cmType, h.side] using m
      exact ⟨i, rfl⟩⟩

def IsList.sumEquiv (h : IsList K s) (t : Bool) : Fin a ⊕ Fin a ≃ Emb p K :=
  .ofBijective _ (h.bij.comp (f := Sum.elim (Prod.mk t) (Prod.mk !t))
    ⟨by rintro (i | i) (j | j) <;> simp, fun ⟨b, i⟩ => by cases b <;> cases t <;> simp⟩)

theorem continuous_of_isCont {R F T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [NormedField F] [TopologicalSpace T] {ι : R →+* F}
    (h : IsPoint ι) {f : T → R} (c : IsCont R f) : Continuous fun t => ι (f t) := by
  obtain ⟨M, ρ, h0, h1, h⟩ := h
  refine Metric.continuous_iff'.2 fun t ε hε => ?_
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
  filter_upwards [isCont_self_iff.1 c n t] with x m
  rw [dist_eq_norm, ← map_sub]; exact (h n _ m).trans_lt hn

theorem exists_algChar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →ₜ* ℂ_[p]ˣ) (f : G → PadicAlgCl p)
    (h : ∀ g, (χ g : ℂ_[p]) = algebraMap _ _ (f g)) : ∃ μ : G →ₜ* (PadicAlgCl p)ˣ, ∀ g, f g = μ g := by
  have inj := (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  have c : Continuous f := (algebraMap_isometry (PadicAlgCl p) ℂ_[p]).isEmbedding.continuous_iff.2 ((Units.continuous_val.comp χ.continuous).congr h)
  exact ⟨⟨MonoidHom.toHomUnits ⟨⟨f, inj (by rw [← h, map_one, map_one]; rfl)⟩, fun a b => inj (by dsimp only; rw [map_mul, ← h, ← h, ← h, map_mul]; rfl)⟩,
    Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, fun _ => rfl⟩

section
variable {R S : Type} [NormedCommRing R] [NormedCommRing S]

def rep₁ (χ : K.fixingSubgroup →ₜ* Rˣ) : K.fixingSubgroup →ₜ* Matrix Unit Unit R where
  toFun g := .of fun _ _ => χ g
  map_one' := by ext; simp
  map_mul' v w := by ext; simp [Matrix.mul_apply]
  continuous_toFun := continuous_matrix fun _ _ => Units.continuous_val.comp χ.continuous

@[simp] theorem rep₁_apply (χ : K.fixingSubgroup →ₜ* Rˣ) (g i j) : rep₁ χ g i j = χ g := rfl

def characterCocycles₃ (χ : K.fixingSubgroup →ₜ* Rˣ) : Submodule R (K.fixingSubgroup → R) :=
  (Blk.cocycles (rep₁ χ)).comap (.pi fun g => .pi fun _ => .proj g)

theorem mem_characterCocycles_iff {χ : K.fixingSubgroup →ₜ* Rˣ} {z} : z ∈ characterCocycles₃ χ ↔ Continuous z ∧ ∀ g h, z (g * h) = z g + χ g * z h :=
  and_congr ⟨fun h => (continuous_apply ()).comp h, fun h => continuous_pi fun _ => h⟩ (by simp [funext_iff, Matrix.mulVec])

theorem rep_weilToGalois_eq_ofChar (χ : K.fixingSubgroup →ₜ* Rˣ) (w) : rep₁ χ (Blk.weilToGalois w) = Blk.ofChar (onUnits χ) w :=
  Matrix.ext fun _ _ => congrArg Units.val (Blk.onUnits_recip χ w).symm

theorem eq_sum_of_cl [Algebra (Blk.Unr p) R] [Blk.Coef p R] [Algebra (Blk.Unr p) S] [Blk.Coef p S] {Fr : Blk.Frame K} (D : Blk.Bd Fr)
    {χ : K.fixingSubgroup →ₜ* Rˣ} {ψ : K.fixingSubgroup →ₜ* Sˣ} {f : R →+* S} (hf : Blk.IsHom p f) (e : ∀ g, f (χ g) = ψ g)
    (nr : Blk.Near D.c (onUnits χ)) {h : Emb p K → _} (hh : ∀ σ, h σ ∈ characterCocycles₃ ψ) (eh : ∀ σ, cl (onUnits ψ) (h σ) = D.h (onUnits ψ) σ)
    {z} (hz : z ∈ characterCocycles₃ χ) {σ : Fin a → Emb p K} {x : Fin a → R} (ez : cl (onUnits χ) z = ∑ i, x i • D.h (onUnits χ) (σ i)) :
    ∃ v : S, f ∘ z = v • (fun g => (ψ g : S) - 1) + ∑ i, f (x i) • h (σ i) := by
  have k : Blk.Spec f (onUnits χ) (onUnits ψ) := ⟨hf, fun _ => e _⟩
  have m : f ∘ z ∈ characterCocycles₃ ψ := mem_characterCocycles_iff.2 ⟨hf.cont.comp (mem_characterCocycles_iff.1 hz).1, fun g h => by simp [(mem_characterCocycles_iff.1 hz).2, e]⟩
  let L : characterCocycles₃ ψ →ₗ[S] Blk.H (onUnits ψ) :=
    ⟨⟨fun z => cl _ z.1, fun a b => Blk.ofGal_add (rep_weilToGalois_eq_ofChar ψ) a.2 b.2⟩, fun c a => Blk.ofGal_smul (rep_weilToGalois_eq_ofChar ψ) a.2 c⟩
  let y : characterCocycles₃ ψ := ⟨_, m⟩ - ∑ i, f (x i) • ⟨_, hh (σ i)⟩
  have z0 : L y = 0 := by
    have : k.map (cl _ z) = L ⟨_, m⟩ := Blk.map_ofGal (rep_weilToGalois_eq_ofChar χ) k.over hz
    rw [map_sub, ← this, ez, map_sum, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, L.map_smul, D.map_h k nr, ← eh]; rfl
  obtain ⟨v, hv⟩ := (Blk.ofGal_eq_zero (rep_weilToGalois_eq_ofChar ψ) y.2).1 z0
  refine ⟨v (), funext fun g => ?_⟩
  have : y.1 g = _ := congrFun (hv g) ()
  simp [y, Matrix.mulVec] at this ⊢
  linear_combination this

theorem Ratio.exists_matrix [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] {Fr : Blk.Frame K}
    {D : Blk.Bd Fr} {t δ} {x : R} (h : Ratio D t δ x) (hs : IsList K s) (c : Fin a → R) : ∃ N : Matrix (Fin a) (Fin a) R, N.det = (∏ i, c i) * x ∧
    ∀ i, c i • Fr.exp δ (resEmb K (s t i)) = ∑ j, N i j • D.h δ (resEmb K (s t j)) := by
  classical
  obtain ⟨M, rfl, h⟩ := h
  refine ⟨.of fun i j => c i * M.submatrix (hs.equiv t) (hs.equiv t) i j, by rw [Matrix.det_mul_column, Matrix.det_submatrix_equiv_self], fun i => ?_⟩
  refine (congrArg _ (h (hs.equiv t i))).trans ?_
  rw [Finset.smul_sum, ← (hs.equiv t).sum_comp]
  exact Finset.sum_congr rfl fun _ _ => smul_smul ..
end

theorem exp_mem_cocycles (hp : p ≠ 2) {χ : K.fixingSubgroup →ₜ* ℂ_[p]ˣ} {f : PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p} (hf : ∀ g, (χ g : ℂ_[p]) = f g) {z s k h}
    (H : C.Rec.IsExp K z f s k h) : (fun g => h g.1) ∈ characterCocycles₃ χ := by
  obtain ⟨ν, hν⟩ := exists_algChar χ (fun g => f g) hf
  obtain ⟨-, μ, c, Ω, e, -, x, hh⟩ := H
  have k (g : K.fixingSubgroup) : μ g = ν g := Units.ext ((e g).trans (hν g))
  have m := x.mem z hp K.fixingSubgroup_isOpen ⟨fun a ha b hb => (k (⟨a, ha⟩ * ⟨b, hb⟩)).trans (by rw [map_mul, ← k, ← k]),
    continuousOn_iff_continuous_restrict.2 (Units.continuous_val.comp (ν.continuous.congr fun g => (k g).symm))⟩
  refine mem_characterCocycles_iff.2 ⟨continuousOn_iff_continuous_restrict.1
    ((((continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp_continuousOn (m.2 .id)).div_const Ω).congr hh), fun a b => ?_⟩
  rw [hh _ (a * b).2, hh a a.2, hh b b.2, show c (a * b).1 = c a + μ a * c b from m.1 a a.2 b b.2, e, hf]
  simp only [PadicComplex.coe_eq, map_add, map_mul]; ring

theorem isCont_univ {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] :
    IsCont (Iwasawa Λ G) fun g => (Iwasawa.univChar Λ G g).1 := isCont_self_iff.2 fun n t => by
  obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (J := IsLocalRing.maximalIdeal (Iwasawa Λ G)) (χ := Iwasawa.univChar Λ G)
    (fun u => PComplete.mem_maximalIdeal p Λ (by simpa using u.map (Iwasawa.aug Λ G))) (fun g u => by simpa using u.map (Iwasawa.aug Λ G)) n
  filter_upwards [((continuous_const_mul t⁻¹).tendsto' t 1 (by simp)).eventually U.mem_nhds_one] with g m
  have := Ideal.mul_mem_left _ (Iwasawa.univChar Λ G t).1 (hU _ m)
  rwa [mul_sub, mul_one, ← Units.val_mul, ← map_mul, mul_inv_cancel_left] at this

theorem algebraMap_mem_cocycleFam_base {Γ R : Type} (S : Type) [Group Γ] [TopologicalSpace Γ] [CommRing R] [CommRing S] [Algebra R S] {r : MatRep Γ Unit R} {z}
    (m : z ∈ r.cocycleFam R ∅ R) : (fun g _ => algebraMap R S (z g ())) ∈ (r.base S).cocycleFam R ∅ S :=
  IsContCocycle.map m ((Algebra.linearMap R S).compLeft Unit) fun g x => funext fun i => (algebraMap R S).map_mulVec (r g) x i

theorem isDagger_map {Γ R F : Type} [Group Γ] [TopologicalSpace Γ] [CommRing R] [CA.IsCNL R] [Field F] (f : R →+* F) {r : MatRep Γ Unit R} {d}
    (hd : C.Gal.IsLocDet R r d) (χ : Γ → F) (e h : Fin a → Γ → F) (c : Fin a ⊕ Fin a → Γ →₀ F)
    (mem : ∀ V : Submodule F (Γ → F), (∀ {z}, z ∈ r.cocycleFam R ∅ R → (fun g => f (z g ())) ∈ V) → ∀ j, Option.elim' (χ - 1) (Sum.elim e h) j ∈ V)
    (cτ : ∀ i, C.Gal.val (c i) (χ - 1) = 0) (ce : ∀ i j, C.Gal.val (c (.inr i)) (e j) = 0) (ch : (Matrix.of fun i j => C.Gal.val (c (.inr i)) (h j)) = 1)
    (g u) (ne : χ g ≠ 1) (u0 : u ≠ 0) (vol : C.Gal.app (f ∘ d) (Option.elim' (.single g 1) c) = u * (χ g - 1)) (w : Fin a → F)
    (hw : u * ∏ i, w i = (Matrix.of fun i j => C.Gal.val (c (.inl i)) (e j)).det) : C.Gal.IsDagger χ (f ∘ d) e fun i => w i • c (.inr i) := by
  letI := f.toAlgebra
  have hd' := hd.base_local F
  have m := mem (((r.base F).cocycleFam R ∅ F).comap (.pi fun g => .pi fun _ => .proj g)) (algebraMap_mem_cocycleFam_base F)
  exact WedgeDagger.isDagger hd' (χ := χ) (e := e) (h := h) m cτ ce ch ne u0 vol hw

namespace Halves
variable {G Λ F : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F] [IsUltrametricDist F] {E : Edge p G} {ι : Λ →+* F} {Fr : Blk.Frame K} {D : Blk.Bd Fr}
  {π : K.fixingSubgroup →ₜ* G} {j : Blk.Unr p →+* Λ} (H : Halves D E π j) (hι : IsPoint ι)

def hAt (χ : Chars G ℂ_[p]) (σ : Emb p K) : K.fixingSubgroup → F := ∑ l, E.val ι (H.m σ l) χ • (hι.evHom χ ∘ H.z l)

variable (F π) in
def tau (χ : Chars G ℂ_[p]) (g : K.fixingSubgroup) : F := algebraMap ℂ_[p] F (χ (π g)) - 1

theorem val_tau (χ σ) : C.Gal.val (chainAt ι (H.c σ) χ) (tau F π χ) = 0 :=
  (val_sum_single ..).trans (Finset.sum_eq_zero fun g m => by
    simp [tau, show π g = 1 from Abelianization.commutator_subset_ker π.toMonoidHom (H.comm σ g m)])

open Classical in
theorem val_hAt : ∀ᶠ χ in E.near ℂ_[p], ∀ σ τ, C.Gal.val (chainAt ι (H.c σ) χ) (H.hAt hι χ τ) = if σ = τ then 1 else 0 := by
  refine eventually_all.2 fun σ => eventually_all.2 fun τ => ?_
  filter_upwards [(Has.sum hι .univ fun l => (has_val ι (H.over_m τ l)).mul hι ((hasC ι (H.over_c σ)).val hι fun g => has_ev E hι (H.z l g))).eq
    (has_ev E hι (if σ = τ then 1 else 0)) ((H.dual σ τ).trans (by simp))] with χ e
  rw [← WedgeDagger.lin_apply, hAt, map_sum]; simp only [map_smul]
  exact e.trans (by split_ifs; exacts [map_one _, map_zero _])

structure Spans (s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p) (t : Bool) (χ : Chars G ℂ_[p]) (e : Fin a → K.fixingSubgroup → F) (x : F) : Prop where
  mem : ∀ V : Submodule F _, tau F π χ ∈ V → (∀ σ, H.hAt hι χ σ ∈ V) → ∀ i, e i ∈ V
  kill : ∀ i j, C.Gal.val (chainAt ι (H.c (resEmb K (s (!t) i))) χ) (e j) = 0
  det : (Matrix.of fun i j => C.Gal.val (chainAt ι (H.c (resEmb K (s t i))) χ) (e j)).det = x

theorem exists_det (hs : IsList K s) (t : Bool) : ∃ d, C.Gal.IsLocDet (Iwasawa Λ G) (locUniv Λ π) d ∧ ∃ u : (Iwasawa Λ G)ˣ, ∀ g,
    ∀ᶠ χ in E.near ℂ_[p], C.Gal.app (hι.evHom χ ∘ d) (Option.elim' (.single g 1) fun i => chainAt ι (H.c (hs.sumEquiv t i)) χ) =
      hι.evHom χ u * tau F π χ g := by
  classical
  obtain ⟨d, hd, u, h⟩ := H.det
  let ε := (hs.sumEquiv t).symm.optionCongr
  refine ⟨_, WedgeDagger.reindex hd ε, u, fun g => ?_⟩
  filter_upwards [(HasBoundaryChainValues.app hι (c := Option.elim' (.single g 1) H.c) (f := fun i χ => Option.elim' (.single g 1) (fun σ => chainAt ι (H.c σ) χ) i)
    (by rintro (_ | σ); exacts [⟨Unit, .univ, fun _ => g, _, _, fun _ => has_one hι, by simp, by simp⟩, hasC ι (H.over_c σ)])
    fun g => has_ev E hι (d g)).eq (has_ev E hι _) (h g)] with χ e
  refine (WedgeDagger.app_reindex (hι.evHom χ ∘ d) ε _).trans (.trans (.trans (congrArg _ (funext ?_)) e) ?_)
  · rintro (_ | σ) <;> simp [ε, -Equiv.optionCongr_symm]
  · rw [map_mul, map_sub, map_one]; exact congrArg (_ * · : F → F) (congrArg (· - 1) (ev_of ι _ χ))

theorem exists_cocycleFam_eq_tau : ∃ z ∈ (locUniv Λ π).cocycleFam (Iwasawa Λ G) ∅ (Iwasawa Λ G), ∀ χ, tau F π χ = fun g => hι.evHom χ (z g ()) := by
  have c : (locUniv Λ π).Cont (Iwasawa Λ G) := .ofChar ((isCont_univ Λ).comp π.continuous)
  refine ⟨_, IsContCocycle.cobd (c.orbit (1 : Unit → Iwasawa Λ G)) nofun, fun χ => funext fun g => ?_⟩
  rw [show cobd ((locUniv Λ π).tensor (Iwasawa Λ G)) 1 g () = Iwasawa.of Λ (π g) - 1 by simp [cobd, locUniv, MatRep.ofChar, Matrix.mulVec], map_sub, map_one]
  rw [IsPoint.evHom_apply, ev_of]; rfl

variable {H hι} in
theorem Spans.isDagger [CA.IsCNL Λ] {t χ e x} (h : H.Spans hι s t χ e x) (hs : IsList K s) {d} (hd : C.Gal.IsLocDet (Iwasawa Λ G) (locUniv Λ π) d)
    (du : open Classical in ∀ σ τ, C.Gal.val (chainAt ι (H.c σ) χ) (H.hAt hι χ τ) = if σ = τ then 1 else 0) {g u} (ne : tau F π χ g ≠ 0) (u0 : u ≠ 0)
    (vol : C.Gal.app (hι.evHom χ ∘ d) (Option.elim' (.single g 1) fun i => chainAt ι (H.c (hs.sumEquiv t i)) χ) = u * tau F π χ g)
    {w : Fin a → F} (hw : u * ∏ i, w i = x) :
    C.Gal.IsDagger (fun g => algebraMap ℂ_[p] F (χ (π g))) (hι.evHom χ ∘ d) e fun i => w i • chainAt ι (H.c (resEmb K (s (!t) i))) χ := by
  classical
  simp only [show ∀ i, resEmb K (s (!t) i) = hs.sumEquiv t (.inr i) from fun _ => rfl]
  refine isDagger_map (r := locUniv Λ π) (hι.evHom χ) hd (fun g => algebraMap ℂ_[p] F (χ (π g))) e (fun i => H.hAt hι χ (hs.sumEquiv t (.inr i)))
    (fun i => chainAt ι (H.c (hs.sumEquiv t i)) χ) (fun V up => ?_) (fun i => H.val_tau (ι := ι) χ (hs.sumEquiv t i)) h.kill (by ext; simp [du, Matrix.one_apply]) g u
    (by rwa [tau, sub_ne_zero] at ne) u0 vol w (hw.trans (h.det.symm.trans (congrArg Matrix.det (Matrix.ext fun _ _ => rfl))))
  have mτ : tau F π χ ∈ V := by
    obtain ⟨z, m, e⟩ := exists_cocycleFam_eq_tau (π := π) hι
    rw [e]; exact @up z m
  have mh σ : H.hAt hι χ σ ∈ V := by
    rw [hAt]; exact V.sum_mem fun l _ => V.smul_mem _ (@up (fun g _ => H.z l g) (H.memCocycleFam l))
  rintro (_ | i | i); exacts [mτ, h.mem V mτ mh i, mh (hs.sumEquiv t (.inr i))]

variable (hj : ∀ a, ι (j a) = algebraMap ℂ_[p] F (a : PadicAlgCl p)) (loc : Blk.IsLocal E (onUnits π))
include hj loc

theorem exists_spans (hp : p ≠ 2) {z κ} (hκ : Scales Fr z κ) (hs : IsList K s) (t : Bool) : ∃ u : (Iwasawa Λ G)ˣ, ∀ᶠ χ : Chars G ℂ_[p] in E.near ℂ_[p],
    ∀ f : PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p, (∀ g, (χ (π g) : ℂ_[p]) = f g) → ∀ (k : Fin a → ℤ) (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]),
      (∀ i, C.Rec.IsExp K z f (s t i) (k i) (e i)) → ∀ x, Ratio D t (onUnits (χ.comp π)) x →
      H.Spans hι s t χ (fun i g => algebraMap _ F (e i g)) (hι.evHom χ u * algebraMap _ F ((∏ i, (κ (resEmb K (s t i)) : ℂ_[p]) ^ k i) * x)) := by
  classical
  choose g c sc using hκ
  refine ⟨∏ i, Units.map (Int.castRingHom _).toMonoidHom (c (s t i)) * Iwasawa.univChar Λ G (π (g (s t i))), ?_⟩
  letI : NormedAlgebra (PadicAlgCl p) F := .restrictScalars _ ℂ_[p] F
  filter_upwards [H.val_hAt hι, (E.tendsto_map (algebraMap ℂ_[p] F) (norm_algebraMap' F)).eventually (H.val F ι hι hj),
    loc.near (C := ℂ_[p]) (R := ℂ_[p]) 1 D.c] with χ du val nr f hf k e he x hx
  let ψ := (Chars.map (algebraMap ℂ_[p] F) (norm_algebraMap' F) χ).comp π
  obtain ⟨μ, hμ⟩ := exists_algChar (χ.comp π) (fun g => f g) hf
  obtain ⟨N, det, hN⟩ := hx.exists_matrix hs fun i => (c (s t i) : ℤ) * (f (g (s t i)) : ℂ_[p]) * (κ (resEmb K (s t i)) : ℂ_[p]) ^ k i
  have mh σ : H.hAt hι χ σ ∈ characterCocycles₃ ψ := sum_mem fun l _ => Submodule.smul_mem _ _ (mem_characterCocycles_iff.2
    ⟨continuous_of_isCont (hι.isPoint_evHom χ) ((H.memCocycleFam l).cont.map (.proj ())), fun a b => by
      have : H.z l (a * b) = H.z l a + Iwasawa.of Λ (π a) * H.z l b := by
        simpa [locUniv, MatRep.ofChar, Matrix.mulVec] using congrFun ((H.memCocycleFam l).mul a b) ()
      rw [comp_apply, this, map_add, map_mul, show hι.evHom χ (Iwasawa.of Λ (π a)) = _ from ev_of ι _ χ]; rfl⟩)
  have eh σ : cl (onUnits ψ) (H.hAt hι χ σ) = D.h (onUnits ψ) σ := by
    refine (congrArg _ (funext fun g => (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun l _ => ?_))).trans (val (onUnits ψ) (fun _ => rfl) σ)
    rw [E.val_chars_map _ _ fun _ => rfl]
    refine congrArg (_ * · : F → F) ?_
    simp only [comp_apply, IsPoint.evHom_apply, ev, Algebra.smul_def]; rfl
  have key i : ∃ v : F, (fun g : K.fixingSubgroup => algebraMap _ F (e i g)) = v • tau F π χ + ∑ l, algebraMap _ F (N i l) • H.hAt hι χ (resEmb K (s t l)) :=
    eq_sum_of_cl D (χ := χ.comp π) (ψ := ψ) (f := algebraMap ℂ_[p] F) ⟨continuous_algebraMap _ _, fun _ => rfl⟩ (fun _ => rfl)
      (nr _ fun _ _ => (mul_one _).symm) mh eh (exp_mem_cocycles hp hf (he i))
      ((sc _ μ f (onUnits (χ.comp π)) _ _ hμ (fun w => by rw [Blk.onUnits_recip, ← hμ, ← hf]; rfl) (he i)).trans (hN i))
  choose v hv using key
  have co y i : C.Gal.val (chainAt ι (H.c (hs.sumEquiv t y)) χ) (fun g => algebraMap _ F (e i g)) = ∑ l, if y = .inl l then algebraMap _ F (N i l) else 0 := by
    rw [hv, ← WedgeDagger.lin_apply]; simp only [map_add, map_sum, map_smul]
    simp [WedgeDagger.lin_apply, val_tau, du, show ∀ l, resEmb K (s t l) = hs.sumEquiv t (.inl l) from fun _ => rfl]
  refine ⟨fun V a b i => ?_, fun i j => (co (.inr i) j).trans (by simp), ?_⟩
  · rw [hv]; exact add_mem (V.smul_mem _ a) (sum_mem fun _ _ => V.smul_mem _ (b _))
  trans algebraMap _ F N.transpose.det
  · rw [RingHom.map_det]; exact congrArg _ (Matrix.ext fun i j => (co (.inl i) j).trans (by simp))
  rw [Matrix.det_transpose, det, Finset.prod_mul_distrib, mul_assoc, map_mul, Units.coe_prod, map_prod, map_prod (hι.evHom χ)]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Units.val_mul, map_mul, map_mul, map_intCast, ← hf]
  exact (congrArg₂ _ (map_intCast (hι.evHom χ) _) (ev_of ι _ χ)).symm

end ArtinSoluble.L.CharacterCase.Halves
