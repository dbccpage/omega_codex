import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.BoundedSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.DeterminantGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.GalAux
open Tilt
open PadicHodge (Cfl)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R]
  [hR : Coef p R] [Fintype n] [DecidableEq n] {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} {J : Ivl} {Φ : weil K}
  {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
open C.Gal (val app)

section
variable {G B B' ι κ : Type} [Group G] [CommRing B] [CommRing B'] [Fintype ι] [DecidableEq ι] [Fintype κ] {χ : G → B} {u y : ι → G → B}

variable (χ u) in
def pl (g : Option ι → G) : B := (Matrix.of fun a b => Option.elim' (χ · - 1) u b (g a)).det

theorem map_cramerTerm (f : B →+* B') (g) : f (pl χ u g) = pl (f ∘ χ) (f ∘ u ·) g := by
  rw [pl, f.map_det]; congr 1; ext a (_ | b) <;> simp

theorem det_option (m : Matrix (Option ι) (Option ι) B) (h : ∀ i, m (some i) none = 0) : m.det = (m.submatrix some some).det * m none none := by
  rw [← m.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} ι).symm, ← Matrix.fromBlocks_toBlocks (m.submatrix (Equiv.symm _) _),
    show (m.submatrix (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm).toBlocks₁₂ = 0 from Matrix.ext fun i _ => h i,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique (n := Unit)]; rfl

theorem pl_eq_pl_mul_det (m : Matrix ι ι B) (k : ι → B) (h : ∀ j g, y j g = (χ g - 1) * k j + ∑ i, u i g * m i j) (g) : pl χ y g = pl χ u g * m.det := by
  have : _ = m.det * 1 := det_option (.of (Option.elim' (Option.elim' 1 k) fun i => Option.elim' 0 (m i))) fun _ => rfl
  rw [← mul_one m.det, ← this, pl, pl, ← Matrix.det_mul]; congr 1; ext a (_ | b) <;> simp [Matrix.mul_apply, h]

theorem app_pl_eq_det_mul {c : ι → G →₀ B} (h : ∀ i, val (c i) (χ · - 1) = 0) (g) :
    app (pl χ y) (Option.elim' (.single g 1) c) = (Matrix.of fun i j => val (c i) (y j)).det * (χ g - 1) := by
  have (c : Option ι → G →₀ B) : app (pl χ y) c = (Matrix.of fun a b => val (c a) (Option.elim' (χ · - 1) y b)).det :=
    (C.Gal.app_multilinear Matrix.detRowAlternating.toMultilinearMap (fun g b => Option.elim' (χ · - 1) y b g) c).trans
      (congrArg Matrix.detRowAlternating (funext₂ fun _ _ => by simp [Finsupp.linearCombination_apply, Finsupp.sum]))
  rw [this, det_option _ (by exact h)]; exact congrArg _ (by simp)

theorem span_of_minors {X Y : Type} (x : X → ι → B) (g : Y → ι → X) (h : Ideal.span (Set.range fun y => (Matrix.of fun i => x (g y i)).det) = ⊤) (v) :
    v ∈ Submodule.span B (Set.range x) := Submodule.mem_of_span_top_of_smul_mem _ _ h _ <| by
  rintro ⟨_, y, rfl⟩
  have (m : Matrix ι ι B) : m.det • v = ∑ i, (v ᵥ* m.adjugate) i • m i := by rw [← Matrix.vecMul_eq_sum]; simp [Matrix.adjugate_mul, Matrix.vecMul_smul]
  simp only [this]; exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g y i, rfl⟩)

theorem exists_forms {χ : G →* B} {γ} (un : IsUnit (χ γ - 1)) (coc : ∀ i g h, u i (g * h) = u i g + χ g * u i h)
    (top : Ideal.span (Set.range (pl χ u)) = ⊤) (i) : ∃ c : G →₀ B, (∀ g ∈ c.support, g ∈ commutator G) ∧ val c (χ · - 1) = 0 ∧
      ∀ j, val c (u j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (span_of_minors (fun g b => Option.elim' (χ · - 1) u b g) id top fun b => if some i = b then 1 else 0)
  replace hc : val c (χ · - 1) = 0 ∧ ∀ j, val c (u j) = if i = j then 1 else 0 := by
    simpa [funext_iff, Option.forall, Finsupp.linearCombination_apply, Finsupp.sum] using hc
  obtain ⟨t, ht⟩ := un.exists_left_inv
  have key (y : G → B) (h : ∀ g h, y (g * h) = y g + χ g * y h) : val (t • c.mapDomain fun g => γ * g / (g * γ)) y = val c y - t * y γ * val c (χ · - 1) := by
    simp only [val, map_smul, Finsupp.linearCombination_mapDomain]
    simp only [Finsupp.linearCombination_apply, smul_eq_mul, Finsupp.mul_sum, ← Finsupp.sum_sub, Function.comp, cocycle_apply_commutator h]
    exact Finsupp.sum_congr fun g _ => by linear_combination c g * y g * ht
  simp only [hc.1, mul_zero, sub_zero] at key
  refine ⟨_, fun g m => ?_, (key _ fun _ _ => by rw [map_mul]; ring).trans hc.1, fun j => (key _ (coc j)).trans (hc.2 j)⟩
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul m))
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_div, map_mul, map_mul, mul_comm, div_self']
end

variable {F : Type} [NormedField F] [Algebra (Unr p) F] [Coef p F] {η : Kˣ →ₜ* Fˣ} {χ : K.fixingSubgroup →ₜ* F}

theorem expand {ι : Type} [Fintype ι] (h : ∀ w, χ (weilToGalois w) = η (recip w)) (b : Module.Basis ι F (H η)) {u : ι → K.fixingSubgroup → F}
    (hu : ∀ i, u i ∈ CharacterCocycles₄ χ ∧ ofGal _ (fun g _ => u i g) = b i) (y) (hy : y ∈ CharacterCocycles₄ χ) :
    ∃ k, ∀ g, y g = (χ g - 1) * k + ∑ i, u i g * b.repr (ofGal _ fun g _ => y g) i := by
  obtain ⟨L, hL⟩ := exists_class h
  have e (i) := (hL _ (hu i).1).1.trans (hu i).2
  simpa [sub_eq_iff_eq_add, (hL y hy).1, mul_comm] using
    (hL (y - ∑ i, b.repr (L y) i • u i) (sub_mem hy (sum_mem fun i _ => (CharacterCocycles₄ χ).smul_mem _ (hu i).1))).2.1 (by simp [e])

open IsLocalRing Classical in
theorem core {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [TopologicalSpace Λ] [T1Space Λ]
    [Algebra (Unr p) Λ] (adic : IsAdic (maximalIdeal Λ)) (np : ¬ IsUnit (p : Λ)) (X : K.fixingSubgroup →ₜ* Λˣ)
    (nil : ∀ g, IsTopologicallyNilpotent (X g - 1 : Λ)) (o : Λ →+* R) (ho : ∀ a : Unr p, o (algebraMap _ _ a) = algebraMap _ _ a) {δ : Kˣ →ₜ* Rˣ}
    (hδ : ∀ w, o (X (weilToGalois w)) = δ (recip w)) {Fr : Frame K} (D : Bd Fr) (near : Near D.c δ) (eps : BlockVolumeForm.NoEps δ) (weak : ∀ u, Weak (δ u - 1 : R))
    (sep : ∀ a b, (∀ f : R →+* F, IsHom p f → Continuous (f ∘ o) → f a = f b) → a = b) :
    ∃ (N : ℕ) (z : Fin N → K.fixingSubgroup → Λ) (m : Emb p K → Fin N → R) (c : Emb p K → K.fixingSubgroup →₀ R),
      (∀ l, Continuous (z l) ∧ ∀ g h, z l (g * h) = z l g + X g * z l h) ∧ (∀ σ, ∀ g ∈ (c σ).support, g ∈ commutator _) ∧
      (∀ σ τ, ∑ l, m τ l * val (c σ) (o ∘ z l) = if σ = τ then 1 else 0) ∧
      (∃ d, C.Gal.IsLocDet Λ (.ofChar X.toMonoidHom) d ∧ ∃ e : Λˣ, ∀ g, app (o ∘ d) (Option.elim' (.single g 1) c) = o (e * (X g - 1))) ∧
      ∀ {F : Type} [NormedField F] [Algebra (Unr p) F] [Coef p F] {f : R →+* F} {η}, Spec f δ η → Continuous (f ∘ o) →
        ∀ σ, ofGal (ofChar η) (fun g _ => f (∑ l, m σ l * o (z l g))) = D.h η σ := by
  obtain ⟨N, z, v, ⟨d, loc, rd, e, he⟩, coc, rv, vol, -⟩ := D.vol_int adic np X
  obtain ⟨Φ, hΦ⟩ := exists_isFrob K
  obtain ⟨γ, un⟩ := recip_surjective.exists.1 (⟨_, near.unit⟩ : ∃ u, IsUnit (δ u - 1 : R))
  choose u hu using fun σ => exists_values hΦ (weak _) un (D.h δ σ)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K.fixingSubgroup →* R, o ∘ (fun g => X g) = ψ := ⟨(o.toMonoidHom.comp (Units.coeHom _)).comp X.toMonoidHom, rfl⟩
  replace he (i g) : o e * pl ψ (o ∘ z i ·) g = o (v i) * o (d g) := by rw [← hψ, ← map_cramerTerm, ← map_mul, ← map_mul]; exact congrArg o (he i g)
  have top {ι : Type} (x : ι → Λ) (a : Λ) (un : IsUnit (o a)) (h : ∀ w : weil K, a * (X (weilToGalois w) - algebraMap (Unr p) Λ
      ⟨_, Subalgebra.algebraMap_mem _ (cyc w.1 : ℤ_[p])⟩) ∈ (Ideal.span (Set.range x)).radical) (I : Ideal R) (le : ∀ i, o (x i) ∈ I) : I = ⊤ :=
    Ideal.radical_eq_top.1 (top_unique (eps.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun w => by
      have := Ideal.radical_mono (J := I.comap o) (Ideal.span_le.2 (Set.range_subset_iff.2 le)) (h w)
      rwa [← Ideal.comap_radical, Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem _ un, map_sub, hδ, ho] at this))))
  have tv := top v _ (by simpa [hδ]) (rv (weilToGalois γ))
  have pt : ∀ {F : Type} [NormedField F] [Algebra (Unr p) F] [Coef p F] {f : R →+* F} {η}, Spec f δ η → Continuous (f ∘ o) →
      ∃ (χ : K.fixingSubgroup →ₜ* F) (b : Module.Basis (Emb p K) F (H η)), χ = f ∘ ψ ∧ b = D.h η ∧ (∀ σ, f ∘ u σ ∈ CharacterCocycles₄ χ) ∧ (∀ i σ, f ∘ o ∘ z i σ ∈ CharacterCocycles₄ χ) ∧
        ∀ y ∈ CharacterCocycles₄ χ, ∃ k, ∀ g, y g = (χ g - 1) * k + ∑ i, (f ∘ u i) g * b.repr (ofGal _ fun g _ => y g) i := fun {F} _ _ _ f η k c => by
    obtain ⟨χ, eq⟩ : ∃ χ : K.fixingSubgroup →ₜ* F, χ = f ∘ ψ :=
      ⟨⟨f.toMonoidHom.comp ψ, show Continuous (f ∘ ψ) from hψ ▸ c.comp (Units.continuous_val.comp X.continuous)⟩, rfl⟩
    have hχ (w) : χ (weilToGalois w) = η (recip w) := by simp [eq, ← hψ, hδ, k.eq]
    obtain ⟨b, hb⟩ := D.basis (near.map k.hom.cont fun u _ => k.eq u)
    have (σ : Emb p K) := hu σ k hχ (by simpa [hδ] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 ((nil (weilToGalois Φ)).map (φ := f.comp o) c))
    simp only [D.map_h k near, ← hb] at this
    exact ⟨χ, b, eq, hb, fun σ => (this σ).1, fun i σ => mem_co.2 ⟨c.comp (coc i σ).1, fun _ _ => by simp [(coc i σ).2, eq, ← hψ]⟩, expand hχ b this⟩
  have hd (g) : o (d g) = o e * pl ψ u g := sep _ _ fun f hf c => by
    have k := hf.spec δ
    obtain ⟨χ, b, eq, hb, -, mz, ex⟩ := pt k c
    obtain ⟨i, ne⟩ := not_forall.1 (mt (tv _) (RingHom.ker_ne_top f))
    choose a ha using fun σ => ex _ (mz i σ)
    have w : b.det (fun σ => ofGal _ fun g _ => f (o (z i σ g))) = f (o (v i)) := vol ⟨f.comp o, fun a => (congrArg f (ho a)).trans (hf.comm a)⟩ c
      (fun w => (congrArg f (hδ w)).trans (k.eq _)) (near.map hf.cont fun u _ => k.eq u) i b.det (hb ▸ b.det_self)
    have := congrArg f (he i g)
    simp only [map_mul, map_cramerTerm, ← eq] at this ⊢
    rw [pl_eq_pl_mul_det (b.toMatrix fun σ => ofGal _ fun g _ => f (o (z i σ g))) a ha, ← b.det_apply, w] at this
    exact mul_left_cancel₀ (a := f (o (v i))) ne (by linear_combination -this)
  replace un : IsUnit (ψ (weilToGalois γ) - 1) := by simpa [← hψ, hδ]
  choose c comm c0 cu using exists_forms (u := u) un (fun σ g h => sep _ _ fun f hf c => by
    obtain ⟨χ, b, eq, -, mu, -⟩ := pt (hf.spec δ) c
    simpa [eq] using (mem_co.1 (mu σ)).2 g h)
    (top d 1 (by simp) (fun w => Ideal.mul_mem_left _ _ (rd w)) _ fun g => hd g ▸ Ideal.mul_mem_left _ _ Ideal.mem_span_range_self)
  have ap (g) : app (fun g => o (d g)) (Option.elim' (.single g 1) c) = o e * (ψ g - 1) := by
    simp only [hd]; rw [C.Gal.app_mul, app_pl_eq_det_mul c0, show (Matrix.of fun i j => val (c i) (u j)) = 1 from Matrix.ext cu, Matrix.det_one, one_mul]
  obtain ⟨N', ⟨E⟩⟩ := Finite.exists_equiv_fin (Fin N × Emb p K)
  have := span_of_minors (fun l σ => val (c σ) (o ∘ z (E.symm l).1 (E.symm l).2)) (fun i σ => E (i, σ)) (tv _ fun i => Ideal.subset_span ⟨i, by
    have := congrArg (app · (Option.elim' (.single (weilToGalois γ) 1) c)) (funext (he i))
    simp only [C.Gal.app_mul, ap, app_pl_eq_det_mul c0, mul_left_comm (o (v i))] at this
    rw [← un.mul_right_cancel ((e.isUnit.map o).mul_left_cancel this)]
    exact (Matrix.det_transpose _).symm.trans (congrArg _ (by ext; simp))⟩)
  choose m hm using fun τ => (Submodule.mem_span_range_iff_exists_fun R).1 (this fun σ => if σ = τ then 1 else 0)
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hm
  refine ⟨N', fun l => z (E.symm l).1 (E.symm l).2, m, c, fun _ => coc _ _, comm, fun σ τ => hm τ σ,
    ⟨d, loc, e, fun g => (ap g).trans (by simp [← hψ])⟩, fun {F} _ _ _ f η k cf τ => ?_⟩
  obtain ⟨χ, b, eq, hb, -, mz, ex⟩ := pt k cf
  obtain ⟨a, ha⟩ := ex (fun g => f (∑ l, m τ l * o (z (E.symm l).1 (E.symm l).2 g))) (by
    convert (CharacterCocycles₄ χ).sum_mem (t := .univ) fun l _ => (CharacterCocycles₄ χ).smul_mem (f (m τ l)) (mz (E.symm l).1 (E.symm l).2) using 1; ext; simp)
  rw [← hb]
  refine b.ext_elem fun σ => ?_
  generalize b.repr (ofGal _ _) = x at ha ⊢
  have : f (∑ l, m τ l * val (c σ) (o ∘ z (E.symm l).1 (E.symm l).2)) = f (val (c σ) (ψ · - 1)) * a + ∑ i, f (val (c σ) (u i)) * x i := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc,
      Finset.sum_comm (s := (c σ).support), mul_left_comm (f (m τ _))] using Finset.sum_congr (s₁ := (c σ).support) rfl fun g _ => congrArg (f (c σ g) * ·) (ha g)
  simpa [hm, c0, cu, Finsupp.single_apply, eq_comm] using this

end ArtinSoluble.L.Blk.GalAux
