import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Filter
open Ideal.Quotient (mkₐ mk_surjective eq_zero_iff_mem)
open scoped Classical
variable {O Λ V α κ G σ τ : Type} [CommRing O] [CommRing Λ] [CommRing V] [IsCNL Λ] [IsCNL V] [Finite α] [Finite κ]

theorem ev_span (a : G → V) : ∀ᶠ s : Finset G in atTop, ∀ J : Ideal V, (∀ g : s, a g ∈ J) → ∀ g, a g ∈ J := by
  obtain ⟨s, h⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ ((Submodule.fg_iff_compact _).1 (IsNoetherian.noetherian (⨆ g, Ideal.span {a g}))) _ le_rfl
  exact (eventually_ge_atTop s).mono fun t l J m g => (h.trans (iSup₂_le fun g k => J.span_singleton_le_iff_mem.2 (m ⟨g, l k⟩)))
    (Ideal.mem_iSup_of_mem g (Ideal.mem_span_singleton_self _))

variable (α Λ) in
theorem exists_disc : ∃ (N : ℕ) (X : α → MvPowerSeries (Fin N) Λ), (∀ i, X i ∈ maximalIdeal _) ∧
    (∀ i, ∃ d : Derivation Λ (MvPowerSeries (Fin N) Λ) (MvPowerSeries (Fin N) Λ), ∀ k, d (X k) = if i = k then 1 else 0) ∧
    ∀ (V : Type) [CommRing V] [IsCNL V] (φ : Λ →+* V) (x : α → V), (∀ i, x i ∈ maximalIdeal V) →
      ∃! π : MvPowerSeries (Fin N) Λ →+* V, (∀ a, π (.C a) = φ a) ∧ ∀ i, π (X i) = x i := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  refine ⟨N, fun i => .X (e i), fun i u => by simpa using u.map MvPowerSeries.constantCoeff, fun i => ?_, fun V _ _ φ x m => ?_⟩
  · obtain ⟨d, h, v, -⟩ := SerAux.exists_tan (AlgHom.id Λ (MvPowerSeries (Fin N) Λ)) fun k => if e i = k then 1 else 0
    exact ⟨.mk' d h.1, fun k => (v _).trans (by simp)⟩
  let := φ.toAlgebra
  obtain ⟨π, h⟩ := CA.exists_eval (R := Λ) _ (fun i => x (e.symm i)) fun _ => m _
  exact ⟨π.toRingHom, ⟨π.commutes, by simp [h]⟩, fun θ k => congrArg AlgHom.toRingHom
    (SerAux.alg_ext (maximalIdeal V) (F := π) (G := ⟨θ, k.1⟩) (fun i => h i ▸ m _) (show ∀ i, π (.X i) = θ (.X i) by simp [h, ← k.2])).symm⟩

variable (μ : κ → Multiset α)

theorem jacobian (φ : Λ →+* V) {𝔭 : Ideal V} (pr : 𝔭.IsPrime) (x : α → V) (y : κ → G → V) (a : κ → G → Λ) (mx : ∀ i, x i ∈ maximalIdeal V)
    (my : ∀ k g, y k g ∈ maximalIdeal V) (rel : ∀ k g, ((μ k).map x).prod * y k g = φ (a k g)) (ne : ∀ k, ((μ k).map x).prod ∉ 𝔭)
    (gen : ∀ J : Ideal V, (∀ i, x i ∈ J) → (∀ k g, y k g ∈ J) → ∀ v, ∃ c, v - φ c ∈ J)
    (univ : ∀ (T : Type) [CommRing T] [IsCNL T] (ψ : Λ →+* T) (x' : α → T) (y' : κ → G → T), IsLocalHom ψ → (∀ i, x' i ∈ maximalIdeal T) →
      (∀ k g, y' k g ∈ maximalIdeal T) → (∀ k, ((μ k).map x').prod ∈ nonZeroDivisors T) → (∀ k g, ((μ k).map x').prod * y' k g = ψ (a k g)) →
      ∃ θ : V →+* T, (∀ c, θ (φ c) = ψ c) ∧ ∀ i, θ (x i) = x' i) : Jacobian φ 𝔭 := by
  obtain ⟨s, hs⟩ := (eventually_all.2 fun k => (ev_span (a k)).and (ev_span (y k))).exists
  obtain ⟨N, X, mX, der, U⟩ := exists_disc Λ (α ⊕ κ × s)
  choose d hd using der
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin (κ × s)
  have sm : ∀ i, Sum.elim x (fun b : κ × s => y b.1 b.2) i ∈ maximalIdeal V := Sum.forall.2 ⟨mx, fun _ => my _ _⟩
  obtain ⟨π, ⟨πC, πX⟩, -⟩ := U V φ _ sm
  obtain ⟨M, hM, dM⟩ : ∃ M : κ → MvPowerSeries (Fin N) Λ, (∀ {T : Type} [CommRing T] (f : MvPowerSeries (Fin N) Λ →+* T) k,
      f (M k) = ((μ k).map fun i => f (X (.inl i))).prod) ∧ ∀ b k, d (.inr b) (M k) = 0 :=
    ⟨fun k => ((μ k).map fun i => X (.inl i)).prod, fun f k => by simp [map_multiset_prod], fun b k => by
      dsimp only; induction μ k using Multiset.induction with
      | empty => simp
      | cons i m ih => simp [ih, hd]⟩
  obtain ⟨E, hE⟩ : ∃ E : Fin c → MvPowerSeries (Fin N) Λ, ∀ b, E (e b) = M b.1 * X (.inr b) - .C (a b.1 b.2) := ⟨_, e.injective.extend_apply _ 0⟩
  have z : ∀ i, π (E i) = 0 := e.surjective.forall.2 fun b => by simp [hE, hM, πX, πC, rel]
  have nM (k : κ) : π (M k) ∉ 𝔭 := by simpa only [hM, πX, Sum.elim_inl] using ne k
  refine ⟨N, c, π, E, fun i => d (.inr (e.symm i)), ?_, RingHom.ext πC, z, ?_, ?_⟩
  · have : IsAdicComplete (Ideal.span (.range X)) (MvPowerSeries (Fin N) Λ) :=
      isAdicComplete_of_le (I := maximalIdeal _) (Ideal.span_le.2 (Set.range_subset_iff.2 mX)) (IsNoetherian.noetherian _)
    have := IsHausdorff.of_isLocalRing ((Ideal.span (.range X)).map π) V (ne_top_of_le_ne_top (maximalIdeal.isMaximal V).ne_top
      (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => show π _ ∈ maximalIdeal V from πX i ▸ sm i))))
    have m (i : α ⊕ κ × s) : π (X i) ∈ (Ideal.span (.range X)).map π := Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    simp only [πX] at m
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span (.range X)) _ (mk_surjective.forall.2 fun v => ?_)
    obtain ⟨c, h⟩ := gen _ (fun i => m (.inl i)) (fun k => (hs k).2 _ fun g => m (.inr (k, g))) v
    exact ⟨.C c, (Ideal.Quotient.eq.2 (by rwa [πC])).symm⟩
  · obtain ⟨T, _, _, q, sq, kq⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T) (q : MvPowerSeries (Fin N) Λ →+* T), Surjective q ∧
        RingHom.ker q = sat (.span (.range E)) (𝔭.comap π) := by
      have l : sat (.span (.range E)) (𝔭.comap π) ≤ 𝔭.comap π := sat_le (pr.comap π) (Ideal.span_le.2 (Set.range_subset_iff.2 (by simp [z]))) le_rfl
      exact ⟨_, inferInstance, Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (pr.comap π).ne_top l), _, mk_surjective, Ideal.mk_ker⟩
    have := isCNL_of_surjective_of_nontrivial q sq
    have := IsLocalHom.of_surjective q sq
    have reg (k : κ) : q (M k) ∈ nonZeroDivisors T := mem_nonZeroDivisors_iff_left.2 (sq.forall.2 fun r h =>
      kq.ge (Smo.sat_cancel (u := M k) (nM k) (kq.le ((map_mul q _ _).trans h))))
    have eq (b : κ × s) : q (M b.1) * q (X (.inr b)) = q (.C (a b.1 b.2)) := by
      simpa [hE, sub_eq_zero] using kq.ge (le_sat (pr.comap π) (Ideal.subset_span ⟨e b, rfl⟩))
    choose y' my' r using fun k g => Ideal.mem_span_singleton_mul.1 (Ideal.mem_comap.1 ((hs k).1 ((Ideal.span {q (M k)} * maximalIdeal T).comap (q.comp MvPowerSeries.C))
      (fun g => Ideal.mem_comap.2 (Ideal.mem_span_singleton_mul.2 ⟨_, map_nonunit q _ (mX _), eq (k, g)⟩)) g))
    obtain ⟨θ, θC, θX⟩ := univ T (q.comp MvPowerSeries.C) (fun i => q (X (.inl i))) y'
      ⟨fun c u => by simpa using (IsUnit.of_map q (.C c) u).map MvPowerSeries.constantCoeff⟩ (fun i => map_nonunit q _ (mX _)) my'
      (by simpa only [hM] using reg) (by simpa only [hM] using r)
    have : θ.comp π = q := (U T (q.comp MvPowerSeries.C) _ fun i => map_nonunit q _ (mX i)).unique ⟨by simp [πC, θC], Sum.forall.2 ⟨by simp [πX, θX],
      fun b => (mul_cancel_left_mem_nonZeroDivisors (reg b.1)).1 (by
        rw [eq]; simpa [hM, πX, map_multiset_prod, θX, θC] using congrArg θ (rel b.1 b.2))⟩⟩ ⟨fun _ => rfl, fun _ => rfl⟩
    exact fun r (h : π r = 0) => kq.le (by simp [← this, h])
  · have dC (i : α ⊕ κ × s) (c : Λ) : d i (.C c) = 0 := (d i).map_algebraMap c
    rw [show Matrix.of (fun i k => d (.inr (e.symm i)) (E k)) = .diagonal fun i => M (e.symm i).1 from Matrix.ext (e.surjective.forall₂.2 fun i k => by
      by_cases h : i = k <;> simp [hE, dM, dC, hd, h]), Matrix.det_diagonal, map_prod]
    exact 𝔭.primeCompl.prod_mem fun i _ => nM _

theorem blow [IsCNL O] (f : Ser O σ →ₐ[O] Ser O τ) {𝔠 : Ideal (Ser O σ)} {I 𝔭 : Ideal (Ser O τ)} (_ : IsNoetherianRing (_ ⧸ 𝔠)) (_ : IsNoetherianRing (_ ⧸ I))
    (pr : 𝔭.IsPrime) (mem : I ≤ 𝔭) (le : 𝔠 ≤ I.comap f) (x : α → Ser O τ) (y : κ → G → Ser O τ) (a : κ → G → Ser O σ) (mx : ∀ i, x i ∈ maximalIdeal _)
    (my : ∀ k g, y k g ∈ maximalIdeal _) (rel : ∀ k g, ((μ k).map x).prod * y k g = f (a k g)) (ne : ∀ k, ((μ k).map x).prod ∉ 𝔭)
    (gen : ∀ J, I ≤ J → (∀ i, x i ∈ J) → (∀ k g, y k g ∈ J) → ∀ c, Ser.X O c ∈ J)
    (univ : ∀ (T : Type) [CommRing T] [IsCNL T] [Algebra O T] (ψ : Ser O σ →ₐ[O] T) (x' : α → T) (y' : κ → G → T), IsLocalHom ψ → 𝔠 ≤ RingHom.ker ψ →
      (∀ i, x' i ∈ maximalIdeal T) → (∀ k g, y' k g ∈ maximalIdeal T) → (∀ k, ((μ k).map x').prod ∈ nonZeroDivisors T) →
      (∀ k g, ((μ k).map x').prod * y' k g = ψ (a k g)) → ∃ θ : Ser O τ →ₐ[O] T, I ≤ RingHom.ker θ ∧ θ.comp f = ψ ∧ ∀ i, θ (x i) = x' i) : SmoothAt f 𝔠 I 𝔭 := by
  have c := Ser.isCompleteNoetherianLocal_series_quotient (I := 𝔠) (ne_top_of_le_ne_top (pr.comap f).ne_top fun _ m => mem (le m))
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top pr.ne_top mem)
  have := IsLocalHom.of_surjective _ (mk_surjective (I := I))
  have l := IsLocalHom.of_surjective _ (mk_surjective (I := 𝔠))
  have M (k : κ) : ((μ k).map fun i => Ideal.Quotient.mk I (x i)).prod = Ideal.Quotient.mk I ((μ k).map x).prod := by rw [map_multiset_prod, Multiset.map_map]; rfl
  refine ⟨c, pr, mem, le, jacobian μ _ (Ideal.map_isPrime_of_surjective mk_surjective (Ideal.mk_ker.trans_le mem)) (fun i => Ideal.Quotient.mk I (x i))
    (fun k g => Ideal.Quotient.mk I (y k g)) (fun k g => Ideal.Quotient.mk 𝔠 (a k g)) (fun i => map_nonunit _ _ (mx i)) (fun k g => map_nonunit _ _ (my k g))
    (fun k g => ?_) (fun k => ?_) (fun J hx hy => mk_surjective.forall.2 fun r => ?_) fun T _ _ ψ x' y' lψ mx my reg rel => ?_⟩
  · rw [M, ← map_mul, rel]; rfl
  · rw [M, Ideal.mem_quotient_iff_mem mem]; exact ne k
  · have := Ideal.span_le.2 (Set.range_subset_iff.2 (gen (J.comap (Ideal.Quotient.mk I)) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) hx hy)) (Ser.sub_const_mem r)
    rw [Ideal.mem_comap, map_sub, ← f.commutes] at this
    exact ⟨Ideal.Quotient.mk 𝔠 (algebraMap O _ (Ser.const O r)), this⟩
  · let := ((ψ.comp (Ideal.Quotient.mk 𝔠)).comp (algebraMap O _)).toAlgebra
    obtain ⟨θ, k, e, h⟩ := univ T ⟨ψ.comp (Ideal.Quotient.mk 𝔠), fun _ => rfl⟩ x' y' ⟨fun r u => l.1 r (lψ.1 _ u)⟩
      (fun r m => (congrArg ψ (eq_zero_iff_mem.2 m)).trans (map_zero ψ)) mx my reg rel
    exact ⟨Ideal.Quotient.lift I θ.toRingHom k, mk_surjective.forall.2 (DFunLike.congr_fun e), h⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.EqualComponents
