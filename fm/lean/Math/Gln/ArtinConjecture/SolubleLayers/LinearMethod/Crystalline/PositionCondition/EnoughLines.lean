import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.Matrices
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Point
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.AnnihilatingLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.FormDefs

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Module Tate Selmer Lines D.Cond

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Z : Set (Place p)} {A R k ν σ ι n m Y : Type} [CommRing A] [CA.IsCNL A] [CommRing R]
  [Algebra A R] [Field k] [Algebra A k] [Fintype ν] [DecidableEq ν] [Fintype σ] [Fintype ι] [Fintype n] [DecidableEq n] [Fintype m]
  {Q : n → Marked p}

theorem mem_sub {ρ : MatRep K.toSubgroup ν R} {ℓ : n → ν → R} (hρ : ρ.IsRep A S) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat 1 (ρ (inK K (Q i).φ)) (ℓ i) 0 0) (e : m → n) {h} : h ∈ ρ.cocycles A (S ∪ primes K (Q ∘ e)) ↔
      h ∈ ρ.cocycles A (S ∪ primes K Q) ∧ ∀ i ∉ Set.range e, ℓ i ⬝ᵥ h (inK K (Q i).τ) = 0 := by
  have out : ∀ i ∉ Set.range e, (Q i).w ∉ S ∪ primes K (Q ∘ e) := fun i n h => h.elim (hQ.not_mem i) fun h =>
    let ⟨j, g, a, b⟩ := Set.mem_iUnion.1 h; n ⟨j, hQ.inj _ _ g a b⟩
  refine ⟨fun hh => ⟨MatRep.cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨e i, le_rfl⟩)) hh,
    fun i n => by simp [hh.unr _ (τ_mem_inertiaOff (hQ.deep i) (out i n))]⟩, fun ⟨hh, z⟩ =>
    lower hh (fun g hg x => by simp [hρ.unr g (inertiaOff_anti Set.subset_union_left hg)]) fun w hw hn => ?_⟩
  obtain ⟨i, hw⟩ := Set.mem_iUnion.1 (hw.resolve_left fun h => hn (.inl h))
  have n : i ∉ Set.range e := by rintro ⟨j, rfl⟩; exact hn (.inr (Set.mem_iUnion.2 ⟨j, hw⟩))
  obtain ⟨b, hb⟩ := (hℓ i).exists_fixed
  have := Bundle.rel (hQ.deep i) hh
  rw [hρ.unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i)), one_mulVec] at this
  exact ⟨_, hQ.deep i, out i n, hw, (Bundle.eq_smul_of_fixed (hℓ i) hb (by linear_combination -this)).trans (by simp [z i n])⟩

theorem sum_deg {v : ι → Place p} (hv : IsReps K (pPlaces p) v) : ∑ i, Dual.pDeg K (v i) = K.toSubgroup.index :=
  sum_pDeg_level (isLevel_pPlaces _) hv

variable (A) in
structure Clean (ρ : MatRep K.toSubgroup ν k) (S : Set (Place p)) (H : Subgroup K.toSubgroup) (γ τ : K.toSubgroup) (a : k) (l : ν → k) : Prop where
  complex : TotallyComplex K.toSubgroup
  level : IsLevel K S
  rep : ρ.IsRep A S
  spans : Submodule.span k (.range ρ) = ⊤
  tame : ∀ w ∈ S \ pPlaces p, localInv (ρ.tate A).lin w = ⊥
  normal : H.Normal
  deep : IsDeepCoset S H γ
  triv : ∀ g ∈ H, ρ g = 1
  central : ∀ g, τ * g * τ⁻¹ * g⁻¹ ∈ H
  eps_τ : eps p τ = 1
  scalar : ρ τ = a • 1
  ne : a ≠ a⁻¹
  line : IsLineMat 1 (ρ γ) l 0 0

variable {ρ : MatRep K.toSubgroup ν k} {H : Subgroup K.toSubgroup} {γ τ : K.toSubgroup} {a : k} {l e : ν → k}

abbrev nrm (τ : K.toSubgroup) (U : Submodule k (K.toSubgroup → ν → k)) := U ⊓ LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => ν → k) τ)

theorem finrank_nrm (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hρ : ρ.IsRep A S) (s : ρ τ = a • 1) (ne : a ≠ 1) (Z) :
    finrank k (ρ.selmerCocyclesTrivialOn A S Z) = Fintype.card ν + finrank k (nrm τ (ρ.selmerCocyclesTrivialOn A S Z)) := by
  have := finite_cocycles hK hS hρ
  rw [← finrank_cut (ρ.selmerCocyclesTrivialOn A S Z) (.proj τ), show (ρ.selmerCocyclesTrivialOn A S Z).map (LinearMap.proj (R := k) (φ := fun _ => ν → k) τ) = ⊤ from Submodule.eq_top_iff'.2 fun x =>
    ⟨_, ⟨hρ.cobd ((a - 1)⁻¹ • x), fun _ _ => ⟨_, fun _ _ => rfl⟩⟩, by have := sub_ne_zero.2 ne; ext; simp [s, smul_mulVec]; field_simp⟩]
  simp

theorem cocycle_conj_of_trivial (nH : H.Normal) (triv : ∀ g ∈ H, ρ g = 1) {h} (hh : h ∈ ρ.cocycles A T) (g) {x} (hx : x ∈ H) : h (g * x * g⁻¹) = ρ g *ᵥ h x := by
  have := hh.mul (g * x * g⁻¹) g
  rw [inv_mul_cancel_right, hh.mul] at this
  simp only [MatRep.lin_apply, triv _ (nH.conj_mem x hx g), one_mulVec] at this; linear_combination -this

theorem eq_zero_of_row (nH : H.Normal) (triv : ∀ g ∈ H, ρ g = 1) (cen : ∀ g, τ * g * τ⁻¹ * g⁻¹ ∈ H) (s : ρ τ = a • 1) (ne : a ≠ 1)
    (irr : ∀ x, (∀ g, l ⬝ᵥ ρ g *ᵥ x = 0) → x = 0) {h} (hh : h ∈ nrm τ (ρ.cocycles A T)) (z : ∀ g ∈ H, l ⬝ᵥ h g = 0) : h = 0 := by
  ext g i
  have := hh.1.mul (τ * g * τ⁻¹ * g⁻¹) (g * τ)
  rw [show τ * g * τ⁻¹ * g⁻¹ * (g * τ) = τ * g by group, irr (h (_ * g⁻¹)) fun x => by
    rw [← cocycle_conj_of_trivial nH triv hh.1 x (cen g), z _ (nH.conj_mem _ (cen g) x)], MatRep.lin_apply, triv _ (cen g), hh.1.mul, hh.1.mul, show h τ = 0 from hh.2] at this
  simpa [s, smul_mulVec, mul_left_eq_self₀, ne] using congrFun this i

namespace Clean
variable (c : Clean A ρ S H γ τ a l)
include c

theorem ne_one : a ≠ 1 := fun e => c.ne (by simp [e])

theorem tate_τ : ρ.tate A τ = a⁻¹ • 1 := by
  have : ρ τ⁻¹ = a⁻¹ • 1 := (eq_inv_smul_iff₀ fun e => c.ne (by simp [e])).2 (by simpa [c.scalar] using (ρ.map_mul τ τ⁻¹).symm)
  simp [MatRep.tate_apply, this, epsChar_eq_one c.eps_τ]

theorem products (one : l ⬝ᵥ e = 1) (h b : n → _) (hh : ∀ i, h i ∈ nrm τ (ρ.cocycles A T)) (hb : ∀ i, b i ∈ nrm τ ((ρ.tate A).cocycles A T))
    (ind : LinearIndependent k b) (z : ∀ g ∈ H, ∑ i, l ⬝ᵥ h i (g * γ) * e ⬝ᵥ b i (g * γ) = 0) : h = 0 := by
  have t' : ∀ g ∈ H, ρ.tate A g = 1 := fun g m => by simp [MatRep.tate_apply, c.triv _ (inv_mem m), epsChar_eq_one (c.deep.eps_H g m)]
  have sp : ∀ x y, (∀ g, x ⬝ᵥ ρ g *ᵥ y = 0) → ∀ M, x ⬝ᵥ M *ᵥ y = 0 := fun x y z M =>
    Submodule.span_induction (p := fun M _ => x ⬝ᵥ M *ᵥ y = 0) (by rintro _ ⟨g, rfl⟩; exact z g) (by simp)
      (by simp +contextual [add_mulVec]) (by simp +contextual [smul_mulVec]) (c.spans.ge trivial)
  have anti : ∀ x ∈ H, ∀ y ∈ H, ∑ i, l ⬝ᵥ h i x * e ⬝ᵥ b i y + ∑ i, l ⬝ᵥ h i y * e ⬝ᵥ b i x = 0 := fun x mx y my => by
    have := congr($(z _ (mul_mem mx my)) - $(z x mx) - $(z y my) + $(z 1 H.one_mem))
    simp only [one_mul, mul_assoc, (hh _).1.mul, (hb _).1.mul, MatRep.lin_apply, c.triv, t', mx, my, one_mulVec, dotProduct_add, mul_add,
      add_mul, Finset.sum_add_distrib] at this
    linear_combination this
  refine funext fun i => eq_zero_of_row c.normal c.triv c.central c.scalar c.ne_one (l := l)
    (fun x z => funext fun j => by simpa [vecMulVec_mulVec, one] using sp l x z (vecMulVec e (Pi.single j 1))) (hh i) fun x mx => ?_
  refine Fintype.linearIndependent_iff.1 ind (l ⬝ᵥ h · x) (eq_zero_of_row c.normal t' c.central c.tate_τ (inv_ne_one.2 c.ne_one) (l := e)
    (fun x z => funext fun j => ?_) (sum_mem fun i _ => Submodule.smul_mem _ _ (hb i)) fun y my => ?_) i
  · simpa [vecMulVec_mulVec, one] using sp x e (fun g => by
      simpa [MatRep.tate_apply, smul_mulVec, mulVec_transpose, dotProduct_comm e, dotProduct_mulVec] using z g⁻¹) (vecMulVec (Pi.single j 1) l)
  have := anti _ (c.normal.conj_mem x mx τ) y my
  simp only [cocycle_conj_of_trivial c.normal c.triv (hh _).1 τ mx, cocycle_conj_of_trivial c.normal t' (hb _).1 τ mx, c.scalar, c.tate_τ, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, mul_assoc a, mul_left_comm _ a⁻¹, ← Finset.mul_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact mul_left_cancel₀ (sub_ne_zero.2 c.ne) (by linear_combination this - a⁻¹ * anti x mx y my)

variable {v : ι → Place p} (hv : IsReps K (pPlaces p) v) {d : ℕ} (hd : K.toSubgroup.index = 2 * d)
include hv hd

theorem ranks {ℓ : n → ν → k} (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (ρ (inK K (Q i).φ)) (ℓ i) 0 0) :
    d * Fintype.card ν + ∑ i, finrank k (localInv (ρ.tate A).lin (v i)) + Fintype.card n ≤ finrank k (nrm τ (ρ.cocycles A (S ∪ primes K Q))) ∧
    d * Fintype.card ν + Fintype.card n ≤ finrank k (nrm τ ((ρ.tate A).selmerCocyclesTrivialOn A (S ∪ primes K Q) (S \ pPlaces p))) := by
  have sp := (isLevel_pPlaces K.toSubgroup).stable
  have sub := c.level.pPlaces_subset
  obtain ⟨_, w, hw⟩ := (c.level.toIsPrimeSet.diff sp).exists_reps
  have lv := Bundle.level c.level Q
  have lp := Bundle.level (isLevel_pPlaces K.toSubgroup) Q
  have hρ := c.rep.mono (Set.subset_union_left (t := primes K Q))
  have dis : ∀ x ∈ primes K Q, x ∉ S := fun x m s => by
    obtain ⟨i, g, a, rfl⟩ := Set.mem_iUnion.1 m
    exact hQ.not_mem i (by simpa using c.level.stable _ (inv_mem a) _ s)
  have df : (S ∪ primes K Q) \ (pPlaces p ∪ primes K Q) = S \ pPlaces p := by grind
  have r1 : IsReps K (pPlaces p ∪ primes K Q) (Sum.elim v fun i => (Q i).w) := reps_sum sp Set.subset_union_left hv
    ⟨fun i => ⟨.inr (Set.mem_iUnion.2 ⟨i, 1, one_mem _, one_smul _ _⟩), fun h => hQ.not_mem i (sub h)⟩,
      fun w h => Set.mem_iUnion.1 (h.1.resolve_left h.2), hQ.inj⟩
  rw [← df] at hw
  have le := Set.union_subset_union_left (primes K Q) sub
  have e1 := finrank_selmerCocyclesTrivialOn c.complex lv lp.stable le hρ r1 hw
  have e2 := finrank_selmerCocyclesTrivialOn (Z := ∅) (v := Empty.elim) c.complex lv (fun _ _ _ h => h) (Set.empty_subset _) hρ ⟨nofun, nofun, nofun⟩
    (Set.diff_empty.symm.subst (motive := (IsReps K · _)) (reps_sum lp.stable le r1 hw))
  rw [finrank_nrm c.complex lv hρ c.scalar c.ne_one, finrank_nrm c.complex lv (hρ.tate lv.pPlaces_subset) c.tate_τ (inv_ne_one.2 c.ne_one)] at e1 e2
  rw [df, Finset.sum_eq_zero fun i _ => Submodule.finrank_eq_zero.2 (c.tame _ (df.le (hw.mem i)))] at e1
  rw [show ρ.selmerCocyclesTrivialOn A _ ∅ = ρ.cocycles A (S ∪ primes K Q) from inf_eq_left.2 fun _ _ _ h => h.elim] at e2
  choose b one fix using fun i => (hℓ i).exists_fixed
  have pos : ∀ ρ : MatRep K.toSubgroup ν k, ρ.IsRep A S → ∀ b : n → _, (∀ i, b i ≠ 0) → (∀ i, ρ (inK K (Q i).φ) *ᵥ b i = b i) →
      Fintype.card n ≤ ∑ i, finrank k (localInv ρ.lin (Q i).w) := fun ρ hρ b z fix => Fintype.card_eq_sum_ones.trans_le
    (Finset.sum_le_sum fun i _ => Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨_, Bundle.mem_localInv_of hρ (hQ.deep i)
      (by simp [hρ.unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i))]) (fix i), z i⟩))
  have p1 := pos ρ c.rep b (fun i z => by simpa [z] using one i) fix
  have p2 := pos _ (c.rep.tate sub) ℓ (fun i z => by simpa [z] using one i) fun i => Bundle.tate_mulVec (hQ.deep i) (by simpa using (hℓ i).vecMul_φ)
  obtain ⟨F, hF⟩ : ∃ F : MatRep K.toSubgroup ν k → Place p → ℕ, ∀ ρ w, finrank k (localInv (MatRep.lin ρ) w) = F ρ w := ⟨_, fun _ _ => rfl⟩
  simp only [hF, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_deg hv, hd, Nat.mul_div_cancel_left _ two_pos, Finset.sum_of_isEmpty,
    add_mul, mul_assoc, zero_mul] at e1 e2 p1 p2 ⊢
  omega

variable [AddCommGroup Y] [Module k Y]

theorem exists_enough (card : Fintype.card σ = d * Fintype.card ν) (inv : ∀ i, localInv ρ.lin (v i) = ⊥)
    (π : (∀ i, Loc K.toSubgroup (v i) → ν → k) →ₗ[k] Y) (onto : ∀ y, ∃ x, (∀ i, x i ∈ ρ.localOneCocycles A (v i)) ∧ π x = y)
    (ker : ∀ x, (∀ i, x i ∈ ρ.localOneCocycles A (v i)) → (π x = 0 ↔ x ∈ Bd ρ v)) (hZ : IsPrimeSet K Z) :
    ∃ W : Finset (Marked p), IsNew K (S ∪ Z) (Subtype.val : W → _) ∧ (∀ q ∈ W, q.w.I ≤ K ∧ q ∈ coset H γ) ∧
      ∀ {n V : Type} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module k V] (Q : n → _) (ℓ : n → ν → k), IsNew K S Q →
        (∀ i, IsLineMat 1 (ρ (inK K (Q i).φ)) (ℓ i) 0 0) → (∀ q : W, ∃ i, Q i = q ∧ ℓ i = l) →
        ∀ j : V →ₗ[k] _, Injective j → LinearMap.range j = nrm τ (ρ.cocycles A (S ∪ primes K Q)) →
          Enough σ (π ∘ₗ locs v ∘ₗ j) fun J => LinearMap.funLeft k k (Charts.sel J) ∘ₗ sf K.toSubgroup Q ℓ ∘ₗ j := by
  classical
  obtain ⟨e, one, fix⟩ := c.line.exists_fixed
  have sub := c.level.pPlaces_subset
  have pos : 0 < d * Fintype.card ν := Nat.mul_pos (by have := K.toSubgroup.index_ne_zero_of_finite; omega)
    (Finset.nonempty_of_sum_ne_zero (ne_zero_of_eq_one one)).card_pos
  have cd : IsCond A ρ S (pPlaces p) (.pi .univ fun i => ρ.localOneCocycles A (v i)) := ⟨c.complex, c.level, c.rep, (isLevel_pPlaces _).stable, sub, hv,
    fun x h i => h i trivial, Submodule.pi_mono fun i _ => by rintro _ ⟨x, rfl⟩; exact loc_mem (c.rep.cobd x) _⟩
  have loc := fun i => (c.rep.isTate (v i)).finrank_contCocycles
  have : ∀ i, FiniteDimensional k (ρ.localOneCocycles A (v i)) := fun i => (loc i).1
  let eq := LinearEquiv.mk cd.incl (fun x => ⟨(x ·), fun i _ => (x i).2⟩) (fun _ => rfl) fun _ => rfl
  have := eq.symm.finiteDimensional
  have top : (Submodule.pi .univ fun i => ρ.localOneCocycles A (v i)).map π = ⊤ := Submodule.eq_top_iff'.2 (by simpa using onto)
  have dim : finrank k Y = 2 * (d * Fintype.card ν) + ∑ i, finrank k (localInv (ρ.tate A).lin (v i)) := by
    have r := finrank_cut (.pi .univ fun i => ρ.localOneCocycles A (v i)) π
    have b := finrank_Bd ρ v
    have i : ∀ i, finrank k (ρ.localOneCocycles A (v i)) = finrank k (localInv (ρ.tate A).lin (v i)) + _ := fun i => (loc i).2.trans
      (congrArg (fun U : Submodule k _ => finrank k U + _) (Submodule.ext fun x => ⟨fun h g m => h ⟨g, m, g.2⟩, fun h g => h (toK g) g.2.1⟩))
    rw [top, finrank_top, show _ ⊓ LinearMap.ker π = Bd ρ v from Submodule.ext fun x => ⟨fun h => (ker x (cd.cocycle x h.1)).1 h.2,
      fun h => ⟨cd.bd h, (ker x (cd.cocycle x (cd.bd h))).2 h⟩⟩, eq.finrank_eq, finrank_pi_fintype] at r
    rw [Finset.sum_eq_zero fun i _ => Submodule.finrank_eq_zero.2 (inv i)] at b
    simp only [i, Finset.sum_add_distrib, ← Finset.sum_mul, sum_deg hv, hd, ← Fintype.card_eq_sum_ones] at r; linarith
  have : FiniteDimensional k Y := .of_finrank_pos (by omega)
  obtain ⟨P, hP⟩ : ∃ P : (K.toSubgroup → ν → k) →ₗ[k] Dual k Y, ∀ T, ∀ h ∈ ρ.cocycles A T, ∀ b ∈ (ρ.tate A).cocycles A T,
      P b (π (locs v h)) = pr A (locs v h) b := by
    obtain ⟨B, hB⟩ := cd.exists_bilin .univ ∅
    obtain ⟨s, hs⟩ := (π.domRestrict _).exists_rightInverse_of_surjective ((LinearMap.range_domRestrict _ _).trans top)
    obtain ⟨P, hP⟩ := (B ∘ₗ s).flip.exists_extend
    refine ⟨P, fun T h hh b hb => ?_⟩
    have mb : b ∈ (ρ.tate A).selmerCocyclesTrivialOn A .univ ∅ := ⟨MatRep.cocycles_mono (Set.subset_univ _) hb, nofun⟩
    have : ∀ x : Submodule.pi .univ fun i => ρ.localOneCocycles A (v i), B (s (π x.1)) ⟨b, mb⟩ = B x ⟨b, mb⟩ := fun x => by
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, hB]
      exact cd.pairing_coboundary_eq_zero ((ker _ (cd.cocycle _ (Subtype.prop _))).1 ((π.map_sub _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun hs (π x.1))))) hb
    exact (LinearMap.congr_fun₂ hP ⟨b, mb⟩ _).trans ((this ⟨locs v h, fun i _ => loc_mem hh _⟩).trans (hB _ _))
  let Ok := fun W => AreLines ρ S (fun _ => l) (fun _ => e) W ∧ ∀ q ∈ W, q.w ∉ Z ∧ q ∈ coset H γ
  let row : (ν → k) → 𝔾 p → Dual k (K.toSubgroup → ν → k) := fun l g => dotProductBilin k k l ∘ₗ .proj (inK K.toSubgroup g)
  have drop : ∀ {ρ : MatRep K.toSubgroup ν k} {l e q J h}, ρ.IsRep A S → q ∉ J → AreLines ρ S (fun _ => l) e (insert q J) →
      (h ∈ ρ.cocycles A (lev K S J) ↔ h ∈ ρ.cocycles A (lev K S (insert q J)) ∧ row l q.τ h = 0) := fun {ρ l e q J h} hρ n o =>
    (mem_sub hρ o.new (fun q => (o.line q q.2).line) fun x : J => ⟨x, by simp⟩).trans (and_congr_right' (by simp +contextual [n, row]))
  let sa : Side k (K.toSubgroup → ν → k) Ok := ⟨fun W => nrm τ (ρ.cocycles A (lev K S W)), (row l ·.τ), (row l ·.φ),
    d * Fintype.card ν + ∑ i, finrank k (localInv (ρ.tate A).lin (v i)), by omega,
    fun n o => (and_congr_left' (drop c.rep n o.1)).trans and_right_comm,
    fun {W} o => Fintype.card_coe W ▸ (c.ranks hv hd o.1.new fun q => (o.1.line q q.2).line).1⟩
  let sb : Side k (K.toSubgroup → ν → k) Ok := ⟨fun W => nrm τ ((ρ.tate A).selmerCocyclesTrivialOn A (lev K S W) (S \ pPlaces p)), (row e ·.τ), (row e ·.φ), _, pos,
    fun n o => (and_congr_left' ((and_congr_left' (drop (c.rep.tate sub) n ⟨fun q m => (o.1.line q m).tate A, o.1.2⟩)).trans and_right_comm)).trans and_right_comm,
    fun {W} o => Fintype.card_coe W ▸ (c.ranks hv hd o.1.new fun q => (o.1.line q q.2).line).2⟩
  have pa : Pairing sa sb (π ∘ₗ locs v) := ⟨P, by simp only [sa, sb]; omega,
    fun W o h hh b hb => by rw [LinearMap.comp_apply, hP _ h hh.1 b hb.1.1]; exact cd.recip o.1 hh.1 hb.1, fun W o n h b hh hb ne ind => by
      obtain ⟨g, mg, z⟩ := not_forall₂.1 (mt (c.products one h b hh (fun i => ⟨(hb i).1.1, (hb i).2⟩) ind) ne)
      obtain ⟨q, cs, dp, un, tm, out, val⟩ := Bundle.exists_prime (A := A) (ν := ν) (κ := k) (T := lev K S W ∪ Z) c.deep
        ((Bundle.level c.level _).union hZ) (fun _ h => .inl (.inl h)) mg
      have o1 := one_smul (𝔾 p) q.w ▸ out 1
      have o2 : ∀ x ∈ W, ∀ g : 𝔾 p, g • q.w ≠ x.w := fun x m g e => out g (.inl (.inr (Set.mem_iUnion.2 ⟨⟨x, m⟩, 1, one_mem _, by simp [e]⟩)))
      have eφ : ρ (inK K q.φ) = ρ γ := by obtain ⟨x, m, e⟩ := cs; rw [Subtype.ext ((coe_φ dp).trans e), map_mul, c.triv x m, one_mul]
      refine ⟨q, fun m => o2 q m 1 (by simp), ⟨⟨(Finset.forall_mem_insert _ _ _).2 ⟨⟨⟨dp, tm⟩, un, fun h => o1 (.inl (.inl h)), eφ ▸ c.line, one, eφ ▸ fix⟩,
        o.1.1⟩, ?_⟩, (Finset.forall_mem_insert _ _ _).2 ⟨⟨fun h => o1 (.inr h), cs⟩, o.2⟩⟩, ne_of_eq_of_ne (Finset.sum_congr rfl fun i _ => ?_) z⟩
      · simp only [D.Distinct, Finset.forall_mem_insert]
        exact ⟨⟨by simp, fun x m g _ e => (o2 x m g e).elim⟩, fun x m => ⟨fun g _ e => (o2 x m g⁻¹ (by simp [← e])).elim, o.1.2 x m⟩⟩
      · rw [← val _ _ (MatRep.cocycles_mono Set.subset_union_left (hh i).1), ← val _ _ (MatRep.cocycles_mono Set.subset_union_left (hb i).1.1)]; rfl⟩
  obtain ⟨W, o, sp⟩ := pa.exists_spans ⟨∅, ⟨by simp, by simp [D.Distinct]⟩, by simp⟩ σ card
  refine ⟨W, ⟨o.1.new.1, fun q => not_or.2 ⟨o.1.new.2 q, (o.2 q q.2).1⟩, o.1.new.3⟩, fun q m => ⟨(o.1.1 q m).unram, (o.2 q m).2⟩,
    fun {n V} _ _ _ _ Q ℓ hQ hℓ has j inj rg => ?_⟩
  choose f fQ fℓ using has
  have low := (c.ranks hv hd hQ hℓ).1
  rw [← rg, LinearMap.finrank_range_of_inj inj] at low
  have : FiniteDimensional k V := .of_finrank_pos (by omega)
  replace sp := sp.mono (t := .range fun J => (LinearMap.ker (LinearMap.funLeft k k (Charts.sel J) ∘ₗ sf K.toSubgroup Q ℓ ∘ₗ j)).map j) (by
    rintro _ ⟨J, le, rfl⟩
    let g := fun q : J => f ⟨q, le q.2⟩
    refine ⟨(Set.range g).toFinset, Submodule.ext fun h => ?_⟩
    have := mem_sub (h := h) c.rep hQ hℓ g
    rw [show Q ∘ g = Subtype.val from funext fun _ => fQ _] at this
    have fs : (∀ q ∈ J, sa.f q h = 0) ↔ ∀ i ∈ Set.range g, ℓ i ⬝ᵥ h (inK K (Q i).φ) = 0 := by rw [Set.forall_mem_range]; simp [g, fQ, fℓ, sa, row]
    beta_reduce
    rw [← LinearMap.comp_assoc, LinearMap.ker_comp, Submodule.map_comap_eq, rg, sa.mem_selmer_iff₂, fs]
    simp only [sa, Submodule.mem_inf, this, LinearMap.mem_ker, funext_iff, LinearMap.comp_apply, LinearMap.funLeft_apply, Charts.sel, Set.mem_toFinset,
      apply_ite (sf K.toSubgroup Q ℓ h), sf_inl_eq_dotProduct, sf_inr_eq_dotProduct, Pi.zero_apply, ite_eq_iff', forall_and]; clear * -; tauto)
  refine ⟨?_, fun y => ?_, fun φ z => sp.form φ ?_⟩
  · obtain ⟨_, ⟨J, rfl⟩, r⟩ := sp.rank
    rw [← (Submodule.equivMapOfInjective j inj _).finrank_eq] at r
    generalize LinearMap.funLeft k k (Charts.sel J) ∘ₗ sf K.toSubgroup Q ℓ ∘ₗ j = F at r
    have := F.finrank_range_add_finrank_ker; have := (LinearMap.range F).finrank_le
    rw [finrank_pi] at this; omega
  · obtain ⟨h, m, rfl⟩ := sp.onto.ge (Submodule.mem_top (x := y))
    obtain ⟨x, rfl⟩ : h ∈ LinearMap.range j := (sSup_le (Set.forall_mem_range.2 fun _ => LinearMap.map_le_range) : _ ≤ LinearMap.range j) m
    exact ⟨x, rfl⟩
  · rintro _ ⟨J, rfl⟩ b α a
    exact z J (fun h u w => (j.map_eq_zero_iff inj).1 (b.le ⟨⟨h, u, rfl⟩, w⟩)) α fun i h u => a i _ ⟨h, u, rfl⟩

end ArtinSoluble.L.Crys.PositionCondition.Clean
