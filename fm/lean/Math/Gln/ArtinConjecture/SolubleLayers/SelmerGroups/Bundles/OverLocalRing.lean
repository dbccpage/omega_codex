import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.OverField
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Freeness

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module Charts KernelFrame

theorem presents_sigma {A R σ ν : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype σ] {I m n : σ → Type}
    [∀ j, Fintype (n j)] {F : ∀ j, Families A R (I j) ν} {D : ∀ j, Matrix (m j) (n j) R} {u : ∀ j, I j → Matrix ν (n j) R}
    (P : ∀ j, Presents (F j) (D j) (u j)) : ∃ (D' : Matrix (Σ j, m j) (Σ j, n j) R) (u' : _),
      Presents (A := A) (fun M _ _ _ _ => ⨅ j, (F j M).comap (LinearMap.funLeft R _ (Sigma.mk (β := I) j))) D' u' := by
  classical
  let U (t : Σ j, I j) : Matrix ν (Σ j, n j) R :=
    Matrix.of fun a => blockDiagonal' (fun j => Matrix.of fun s : I j × ν => u j s.1 s.2) ⟨t.1, t.2, a⟩
  refine ⟨blockDiagonal' D, U, fun M _ _ _ _ => ?_⟩
  have key : ∀ {m : σ → Type} (D : ∀ j, Matrix (m j) (n j) R) (x : _ → M) j i,
      mvec (blockDiagonal' D) x ⟨j, i⟩ = mvec (D j) (fun a => x ⟨j, a⟩) i := by
    intro m D x j i
    simp only [mvec, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single j fun k hk => by simp [blockDiagonal'_apply_ne _ _ _ hk.symm]]; simp
  have h1 : ∀ x : _ → M, mvec (blockDiagonal' D) x = 0 ↔ ∀ j, mvec (D j) (fun a => x ⟨j, a⟩) = 0 := by
    simp [funext_iff, Sigma.forall, key]
  have h2 : ∀ (x : _ → M) t, mvec (U t) x = mvec (u t.1 t.2) fun a => x ⟨t.1, a⟩ := fun x t =>
    funext fun a => key (fun j => Matrix.of fun s : I j × ν => u j s.1 s.2) x t.1 (t.2, a)
  simp only [h1, h2]
  refine ⟨fun x hx => (Submodule.mem_iInf _).2 fun j => (P j M).mapsTo (hx j), fun x hx y hy e => funext fun a =>
    congrFun ((P a.1 M).injOn (hx a.1) (hy a.1) (funext fun t => congrFun e ⟨a.1, t⟩)) a.2, fun y hy => ?_⟩
  choose x hx e using fun j => (P j M).surjOn ((Submodule.mem_iInf _).1 hy j)
  exact ⟨fun a => x a.1 a.2, hx, funext fun t => congrFun (e t.1) t.2⟩

variable {p : ℕ} [Fact p.Prime] {ι ν A R k : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [CommRing R] [Algebra A R] [Field k] [Algebra A k] [Algebra R k] [IsScalarTower A R k] [IsLocalHom (algebraMap R k)]
  {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {E : ImagQuad p} {S Z Z' : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R}

theorem sum_cobd {M : Type} [AddCommGroup M] [Module R M] (B : Matrix ν ν R) (x : ν → M) (n : ν) :
    ∑ j, (B *ᵥ Pi.single j 1 - Pi.single j 1 : ν → R) n • x j = mvec B x n - x n := by
  simp [mvec, sub_smul, Pi.single_apply]

theorem sf_comb_eq_mulVec {σ R' : Type} [Fintype σ] [CommRing R'] [Algebra R R'] (b : σ → K.toSubgroup → ν → R) (c : σ → R') :
    sf K Q (fun i => algebraMap R R' ∘ ℓ i) (comb b c) = (Matrix.of fun a j => sf K Q ℓ (b j) a).map (algebraMap R R') *ᵥ c := by
  simp only [comb_algebra, map_sum, map_smul]
  ext (i | i) <;> simp [mulVec, dotProduct, mul_comm (c _)]

variable (hL : ρ.Lined A E S Z Q ℓ)
include hL

theorem lined_base (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    (ρ.base R').Lined A E S Z Q fun i => algebraMap R R' ∘ ℓ i :=
  hL.map _ (.id A) fun a => (IsScalarTower.algebraMap_apply A R R' a).symm

theorem galMat_base {M} (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R']
    [IsScalarTower A R R'] : (ρ.base R').IsGalMat A S Z Q (fun i => algebraMap R R' ∘ ℓ i) 0 0 (M.map (algebraMap R R')) := by
  have := hM.map hL.bal (hL.rep.mono Set.subset_union_left) _ (.id A) fun a => (IsScalarTower.algebraMap_apply A R R' a).symm
  rwa [show algebraMap R R' ∘ (0 : ι → R) = 0 from funext fun _ => map_zero _] at this

variable (hk : (ρ.base k).IsBundlePoint A S Q fun i => algebraMap R k ∘ ℓ i)
include hk

theorem local_L : ∃ L : Matrix (ι ⊕ ι) ι R, (∃ D : Matrix ι (ι ⊕ ι) R, D * L = 1) ∧ (∃ a, IsUnit (pluckerVector₂ L a)) ∧
    (∃ u : Rˣ, ∀ a, ρ.galVec A S Z Q ℓ a = u * pluckerVector₂ L a) ∧ ρ.lineSpace A S Z Q ℓ = colSpan L ∧
    ∀ (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'],
      (ρ.base R').lineSpace A S Z Q (fun i => algebraMap R R' ∘ ℓ i) = colSpan (L.map (algebraMap R R')) := by
  have := (algebraMap R k).domain_isLocalRing
  obtain ⟨M, hM, hv, -⟩ := hL.exists_galMat
  obtain ⟨h1, h2⟩ := point_mat (lined_base hL k) hk (galMat_base hL hM k)
  obtain ⟨C, hC⟩ := exists_right_inv (algebraMap R k) M.B h2
  obtain ⟨N : Matrix _ ι R, hN⟩ := exists_isKer M.B C hC Fintype.card_sum
  obtain ⟨D, hD⟩ := hN.left_inv (algebraMap R k) M.C h1
  obtain ⟨u, hu⟩ := hN.det
  obtain ⟨a, ha⟩ := exists_minor ((M.C * N).map (algebraMap R k)) fun v e => by
    have := congrArg (D.map (algebraMap R k) *ᵥ ·) e
    simp only [mulVec_mulVec, ← Matrix.map_mul, hD] at this
    simpa using this
  suffices H : _ from ⟨M.C * N, ⟨D, hD⟩, ⟨a, isUnit_of_map_unit (algebraMap R k) _ (by
    rw [pluckerVector₂, RingHom.map_det]; exact ha.isUnit)⟩, ⟨u, fun a => hv ▸ hu _⟩, by exact H R, H⟩
  intro R' _ _ _ _
  rw [image_eq (lined_base hL R') (galMat_base hL hM R'), Matrix.map_mul, colSpan, mulVecLin_mul, LinearMap.range_comp]
  exact congrArg (Submodule.map _) (Submodule.ext (hN.map _).ker_iff)

theorem local_basis (hZ' : IsBalanced E.star K S Z') : ∃ (m : ℕ) (b : Fin m → K.toSubgroup → ν → R),
    m = Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν ∧
    (∀ j, b j ∈ ρ.cocycles A (S ∪ primes K Q)) ∧ (∀ j, sf K Q ℓ (b j) ∈ ρ.lineSpace A S Z Q ℓ ⊔ ρ.lineSpace A S Z' Q ℓ) ∧
    (∃ D : Matrix (Fin m) (ι ⊕ ι) R, D * (Matrix.of fun a j => sf K Q ℓ (b j) a) = 1) ∧
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] h,
      h ∈ ρ.Z1 A (S ∪ primes K Q) M ↔ ∃ c x, h = comb b c + cobd (ρ.tensor M) x := by
  obtain ⟨L, -, -, -, l1, l2⟩ := local_L hL hk
  obtain ⟨L', -, -, -, l1', l2'⟩ := local_L { hL with bal := hZ' } hk
  have hLk := lined_base hL k
  have hρ := hL.rep.mono (Set.subset_union_left (t := primes K Q))
  have hs := point_sup hLk hk hZ'
  rw [l2, l2', colSpan, colSpan, range_mulVecLin, range_mulVecLin, ← Submodule.span_union] at hs
  have := Submodule.exists_fun_fin_finrank_span_eq k
    (Set.range (L.map (algebraMap R k)).col ∪ Set.range (L'.map (algebraMap R k)).col)
  rw [hs, point_Y hLk hk] at this
  obtain ⟨y, y1, y2, y3⟩ := this
  have : ∀ j, ∃ b ∈ ρ.cocycles A (S ∪ primes K Q), sf K Q ℓ b ∈ ρ.lineSpace A S Z Q ℓ ⊔ ρ.lineSpace A S Z' Q ℓ ∧
      y j = algebraMap R k ∘ sf K Q ℓ b := fun j => by
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := y1 j
    · obtain ⟨b, hb, e⟩ := l1.ge ⟨_, mulVec_single_one L i⟩
      exact ⟨b, hb.1, Submodule.mem_sup_left ⟨b, hb, rfl⟩, e ▸ hi.symm⟩
    · obtain ⟨b, hb, e⟩ := l1'.ge ⟨_, mulVec_single_one L' i⟩
      exact ⟨b, hb.1, Submodule.mem_sup_right ⟨b, hb, rfl⟩, e ▸ hi.symm⟩
  choose b b1 b2 b3 using this
  obtain rfl : y = ((Matrix.of fun a j => sf K Q ℓ (b j) a).map (algebraMap R k)).col := funext b3
  rw [← range_mulVecLin] at y2
  refine ⟨_, b, rfl, b1, b2, exists_left_inv (algebraMap R k) _ fun v hv => mulVec_injective_iff.2 y3 (by simpa using hv), ?_⟩
  obtain ⟨m, n, D, u, -, P, -⟩ := hρ.exists_presents_Z1 (E.complex.mono hL.bal.le) (level hL.bal.level Q)
  let B := Sum.elim b fun n => cobd ρ.lin (Pi.single n 1)
  have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (h : _ → _ → M),
      (∃ x, comb B x = h) ↔ ∃ c x, h = comb b c + cobd (ρ.tensor M) x := by
    intro M _ _ h
    have : ∀ x : _ → M, comb B x = comb b (x ∘ .inl) + cobd (ρ.tensor M) (x ∘ .inr) := fun x => by
      ext g n
      exact (Fintype.sum_sum_type _).trans (congrArg _ (sum_cobd (ρ g) _ n))
    exact ⟨fun ⟨x, e⟩ => ⟨_, _, e ▸ this x⟩, fun ⟨c, x, e⟩ => ⟨Sum.elim c x, e ▸ this _⟩⟩
  refine fun M _ _ _ _ h => (span_of_residual P k B (Sum.forall.2 ⟨b1, fun n => hρ.cobd _⟩) (fun h hh => ?_) M h).trans (key M h)
  replace hh : h ∈ (ρ.base k).cocycles A (S ∪ primes K Q) := isContCocycle_base.2 hh
  obtain ⟨c, hc⟩ := y2.ge ⟨h, ⟨hh, nofun⟩, rfl⟩
  have hb : comb b c ∈ (ρ.base k).cocycles A (S ∪ primes K Q) := by
    rw [comb_algebra]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (IsContCocycle.map (b1 j)
      ((IsScalarTower.toAlgHom A R k).toLinearMap.compLeft ν) fun g x => funext ((algebraMap R k).map_mulVec (ρ g) x))
  obtain ⟨x, hx⟩ := point_inj hLk hk.detects (Submodule.sub_mem _ hh hb) (by rw [map_sub, sf_comb_eq_mulVec]; exact sub_eq_zero.2 hc.symm)
  refine (key k h).2 ⟨c, x, sub_eq_iff_eq_add'.1 (hx.symm.trans (funext fun g => ?_))⟩
  exact congrArg (· - x) (base_tensor g x)

omit hk in
theorem isBalanced_star : IsBalanced E.star K S E.star.ConjugatePlaces := .tilde hL.bal.le hL.bal.level

theorem local_sup (hZ' : IsBalanced E.star K S Z') :
    ρ.lineSpace A S Z Q ℓ ⊔ ρ.lineSpace A S Z' Q ℓ = ρ.lineSpace A S ∅ Q ℓ := by
  obtain ⟨m, b, -, -, b2, -, H⟩ := local_basis hL hk hZ'
  refine le_antisymm (sup_le (lineSpace_anti nofun) (lineSpace_anti nofun)) ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨c, x, rfl⟩ := (H R h).1 hh.1
  rw [map_add, hL.sf_coboundary_eq_zero, add_zero, comb_self, map_sum]
  exact Submodule.sum_mem _ fun j _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (b2 j)

theorem local_Y : ∃ (m : ℕ) (Y : Matrix (ι ⊕ ι) (Fin m) R), m = Fintype.card ι + K.toSubgroup.relIndex E.E * Fintype.card ν ∧
    (∃ D : Matrix (Fin m) (ι ⊕ ι) R, D * Y = 1) ∧ ρ.lineSpace A S ∅ Q ℓ = colSpan Y ∧
    ∀ (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'],
      (ρ.base R').lineSpace A S ∅ Q (fun i => algebraMap R R' ∘ ℓ i) = colSpan (Y.map (algebraMap R R')) := by
  obtain ⟨m, b, hm, -, -, hD, H⟩ := local_basis hL hk (isBalanced_star hL)
  suffices H : _ from ⟨m, _, hm, hD, by exact H R, H⟩
  refine fun R' _ _ _ _ => le_antisymm ?_ ?_
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨c, x, rfl⟩ := (H R' h).1 (isContCocycle_base.1 hh.1)
    have : cobd (ρ.base R').lin x = cobd (ρ.tensor R') x := funext fun g => congrArg (· - x) (base_tensor g x)
    exact ⟨c, by rw [map_add, ← this, (lined_base hL R').sf_coboundary_eq_zero, add_zero, sf_comb_eq_mulVec]; rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨comb b c, ⟨isContCocycle_base.2 ((H R' _).2 ⟨c, 0, by simp⟩), nofun⟩, sf_comb_eq_mulVec b c⟩

theorem local_injective (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    {h : K.toSubgroup → ν → M} (hh : h ∈ ρ.Z1 A (S ∪ primes K Q) M)
    (hs : ∀ i, ∑ j, ℓ i j • h (inK K (Q i).τ) j = 0) (hf : ∀ i, ∑ j, ℓ i j • h (inK K (Q i).φ) j = 0) :
    ∃ x, ∀ g, h g = mvec (ρ g) x - x := by
  obtain ⟨m, b, -, -, -, ⟨D, hD⟩, H⟩ := local_basis hL hk (isBalanced_star hL)
  obtain ⟨c, x, e⟩ := (H M h).1 hh
  have key : ∀ (l : ν → R) g, l ᵥ* ρ g = l → ∑ j, (l ⬝ᵥ b j g) • c j = ∑ j, l j • h g j := fun l g hl => by
    have a : ∑ j, (l ᵥ* ρ g) j • x j = ∑ j, l j • mvec (ρ g) x j := congrFun (matVec_mul (replicateRow Unit l) (ρ g) x) ()
    have a' : ∑ j, (l ⬝ᵥ b j g) • c j = ∑ j, l j • comb b c g j :=
      congrFun (matVec_mul (replicateRow Unit l) (Matrix.of fun n j => b j g n) c) ()
    simp [e, a', smul_sub, Finset.sum_add_distrib, ← a, hl]
  have h0 : mvec (Matrix.of fun a j => sf K Q ℓ (b j) a) c = 0 := by
    ext (i | i)
    exacts [(key _ _ (by simp [ρ_τ hL])).trans (hs i), (key _ _ (ℓ_φ hL i)).trans (hf i)]
  have : c = 0 := by rw [← matVec_one (R := R) c, ← hD, matVec_mul, h0]; exact (matVecLin M D).map_zero
  exact ⟨x, by simp [e, this]⟩

theorem local_onto (M : Type) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {σ : Type} [Finite σ]
    (v : σ → Place p) (hv : ∀ j, v j ∈ S) (hinj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j)
    (c : ∀ j, ↥((v j).D ⊓ K) → ν → M) (hc : ∀ j, c j ∈ (ρ.res inf_le_right).cocycleFam A ∅ M) :
    ∃ h ∈ ρ.Z1 A (S ∪ primes K Q) M, ∀ j, ∃ x, ∀ g : ↥((v j).D ⊓ K),
      h ⟨g, g.2.2⟩ = c j g + (mvec (ρ ⟨g, g.2.2⟩) x - x) := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨m, b, -, b1, -, -, H⟩ := local_basis hL hk (isBalanced_star hL)
  choose m' n D u u' P _ using fun j => hL.rep.exists_presents_local (v j)
  obtain ⟨D', U, P'⟩ := presents_sigma P
  let B₀ (j : σ) : Fin m ⊕ σ × ν → K.toSubgroup → ν → R := Sum.elim b fun a => if a.1 = j then cobd ρ.lin (Pi.single a.2 1) else 0
  let B (a) (t : Σ j, ↥((v j).D ⊓ K)) := B₀ t.1 a ⟨t.2, t.2.2.2⟩
  have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : _ → M) t,
      comb B x t = comb b (x ∘ .inl) ⟨t.2, t.2.2.2⟩ + cobd (ρ.tensor M) (fun n => x (.inr (t.1, n))) ⟨t.2, t.2.2.2⟩ := by
    intro M _ _ x t
    ext n
    refine (Fintype.sum_sum_type _).trans (congrArg _ (Eq.trans ?_ (sum_cobd (ρ _) _ n)))
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single t.1 fun j hj => by simp [B, B₀, hj]]
    simp [B, B₀]
  have hB : ∀ j a, B₀ j a ∈ ρ.cocycles A (S ∪ primes K Q) := fun j => Sum.forall.2 ⟨b1, fun a => by
    simp only [B₀, Sum.elim_inr]; split
    exacts [(hL.rep.mono Set.subset_union_left).cobd _, Submodule.zero_mem _]⟩
  obtain ⟨x, hx⟩ := (span_of_residual P' k B (fun a => (Submodule.mem_iInf _).2 fun j =>
    IsContCocycle.transport (hB j a) (Subgroup.inclusion inf_le_right)
      (continuous_inclusion Set.inter_subset_right) (fun _ => False.elim) .id fun _ _ => rfl) (fun y hy => by
    obtain ⟨h, hh, e⟩ := point_onto (lined_base hL k) hk v hv hinj (fun j g => y ⟨j, g⟩) fun j =>
      (isContCocycle_base (R' := k)).2 ((Submodule.mem_iInf _).1 hy j)
    choose z hz using e
    obtain ⟨c, x, rfl⟩ := (H k h).1 (isContCocycle_base.1 hh)
    refine ⟨Sum.elim c fun a => (x - z a.1) a.2, funext fun t => (key k _ t).trans ?_⟩
    have := hz t.1 t.2
    rw [← lin_apply, base_tensor] at this
    change comb b c _ + cobd (ρ.tensor k) (x - z t.1) _ = _
    rw [map_sub, Pi.sub_apply, ← add_sub_assoc]
    exact sub_eq_iff_eq_add.2 this) M fun t => c t.1 t.2).1 ((Submodule.mem_iInf _).2 hc)
  refine ⟨comb b (x ∘ .inl), (H M _).2 ⟨x ∘ .inl, 0, by simp⟩, fun j => ⟨-fun n => x (.inr (j, n)), fun g => ?_⟩⟩
  rw [← tensor_apply, ← cobd_apply, map_neg]
  exact eq_add_neg_of_add_eq ((key M x ⟨j, g⟩).symm.trans (congrFun hx ⟨j, g⟩))

end ArtinSoluble.Bundle
