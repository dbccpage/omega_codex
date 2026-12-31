import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.Vector
namespace ArtinSoluble.L.Rep.Patch
open Matrix Lines IsLocalRing Vec
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R ν ι : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [IsLocalRing R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] {S : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R}

theorem exists_unimod (hS : Tame K S) (hW : W.IsRep A S) (hp : HasNoResidualInvariantsAboveP A W) {c} (hc : Indep A W c) (M : LModel A W S Q) (ℓ) :
    ∃ e v, Indep A W e ∧ (∃ I, IsUnit (v I)) ∧ M.num Q ℓ c = M.delta ℓ e v := by
  obtain ⟨u, h1, h2, h3⟩ := hc
  obtain ⟨n, v, hv, hs⟩ := reps_through (K := K) (isLevel_pPlaces _).toIsPrimeSet (fun i => (h1 i).1) h2
  choose s hs using hs
  obtain rfl : (fun i => v (s i)) = u := funext hs
  choose U hU using fun j => exists_frame hW (hp _ (hv.mem j))
  choose d hd e using fun j i => (hU j).cycle (Pi.single i 1)
  let σ := Σ j, Fin (ArtinSoluble.Dual.pDeg K (v j) * Fintype.card ν)
  have ind : Indep A W fun t : σ => d t.1 t.2 := by
    refine ⟨fun t => v t.1, fun t => ⟨hv.mem _, hd _ _⟩, fun s t ⟨g, hg, h⟩ => congrArg v (hv.inj _ _ g hg h).symm, ?_⟩
    rintro ⟨j, a⟩
    refine ⟨_, (hU j).mem (Pi.single a 1), ?_⟩
    rintro ⟨i, b⟩ h
    obtain rfl : i = j := hv.inj _ _ 1 (one_mem _) (by simpa using h)
    have := e i b
    rw [Vec.row_apply] at this
    simp only [Finsupp.sum, dotProduct_mulVec, ← sum_dotProduct, this]
    simp [Pi.single_apply, eq_comm, σ]
  have π : Fin (2 * half K ν) ≃ σ := (Fintype.equivFinOfCardEq (by simpa [σ] using sum_deg hS.complex hv)).symm
  obtain ⟨a, ha⟩ : ∃ a : Matrix _ _ R, ∀ {E : Type} [AddCommGroup E] [Module R E] (f : σ → E) k,
      ∑ t, a k t • f (π t) = ∑ m, Vec.row (fun g => U (s k) (inK _ g)) (c k) m • f ⟨s k, m⟩ := by
    let a (k) (t : σ) := if s k = t.1 then Vec.row (fun g => U t.1 (inK _ g)) (c k) t.2 else 0
    exact ⟨fun k t => a k (π t), fun f k => (π.sum_comp fun t => a k t • f t).trans (by simp [a, σ, Fintype.sum_sigma])⟩
  refine ⟨_, plucker₂ a, indep_comp ind π.injective, ?_, .trans (funext fun J => det_congr (stable_tame hS.level) M ?_) (num_sum M _ a)⟩
  · have ex (i j) : ∃ x : _ → R, ∀ k, s k = j → ∑ m, Vec.row (fun g => U j (inK _ g)) (c k) m • x m = if k = i then 1 else 0 := by
      obtain rfl | ne := eq_or_ne (s i) j
      swap
      · exact ⟨0, fun k h => by rw [if_neg fun e : k = i => ne (e ▸ h)]; simp⟩
      obtain ⟨h, hh, d⟩ := h3 i
      obtain ⟨y, x, H⟩ := (hU _).span R h hh
      exact ⟨x, fun k hk => (val_cycle (w := v (s i)) (W := W) (by rw [← hk]; exact (h1 k).2) (h := fun g => h (inK _ g)) (fun g => U _ (inK _ g)) y x
        fun g hg => by rw [H, inclusion_subgroupRetraction_of_smul_eq hg]).symm.trans (d k (congrArg v hk))⟩
    choose x hx using ex
    have key := alt_sum (detRowAlternating (R := R)) (fun t i => x i (π t).1 (π t).2) a
    have one : of (fun k => ∑ t, a k t • fun i => x i (π t).1 (π t).2) = 1 := Matrix.ext fun k i => by
      rw [of_apply, Finset.sum_apply]; exact (ha (fun t => x i t.1 t.2) k).trans (hx i _ k rfl)
    obtain ⟨I, -, hI⟩ := exists_of_isUnit_sum ((key.symm.trans ((congrArg det one).trans det_one)) ▸ isUnit_one)
    exact ⟨I, isUnit_of_mul_isUnit_left hI⟩
  rintro E _ _ _ _ h hh (k | i)
  swap
  · simp
  obtain ⟨y, x, H⟩ := (hU (s k)).span E _ (Tate.loc_mem hh _)
  replace H (g : K.toSubgroup) (hg : g • v (s k) = v (s k)) : h g = W.tensor E g y - y + mvec (U (s k) (inK _ g)) x := by
    simpa only [Tate.loc, inclusion_subgroupRetraction_of_smul_eq hg] using H (inK _ g)
  simp only [Sum.elim_inl, Function.comp_apply, ha fun t => d t.1 t.2, map_sub, map_sum, map_smul, val_cycle (h1 k).2 _ y x H,
    val_cycle (hd _ _) _ y x H, e]
  simp [Pi.single_apply]

end ArtinSoluble.L.Rep.Patch
