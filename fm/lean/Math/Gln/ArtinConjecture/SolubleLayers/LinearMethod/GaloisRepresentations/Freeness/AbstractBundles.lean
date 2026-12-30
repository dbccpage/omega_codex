import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Freeness.Nakayama
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.Free
open ArtinSoluble.R ArtinSoluble.R.Divides ArtinSoluble.R.Bundle Function Module Charts
variable {A A' C P G k ι : Type} [CommRing A] [CommRing A'] [CommRing C] [Field k] [Group G] {u : A} {u' : A'}
  {H B N : Subgroup G} [H.Normal] [B.Normal] [Fintype (G ⧸ N)] {Q : Finset P} {T : Submonoid A} {m r : ℕ}

theorem exists_principal [Fintype ι] [DecidableEq ι] (V : Submodule k (ι ⊕ ι → k)) (iso : ∀ a ∈ V, ∀ b ∈ V, form id a b = 0) :
    ∃ J, ∀ a ∈ V, (∀ i, a (sel J i) = 0) → a = 0 := by
  obtain ⟨J, h⟩ := exists_minimal_of_wellFoundedLT (fun J : Finset ι => ∀ a ∈ V, (∀ i ∈ J, a (.inr i) = 0) → ∀ i, a (.inr i) = 0) ⟨.univ, by simp⟩
  refine ⟨J, fun a ha z => ?_⟩
  have f := h.1 a ha fun i hi => by simpa [sel, hi] using z i
  have s (i) (hi : i ∉ J) : a (.inl i) = 0 := by simpa [sel, hi] using z i
  refine funext (Sum.rec (fun i => by_contra fun n => ?_) f)
  refine h.not_prop_of_lt (Finset.erase_ssubset (not_imp_comm.1 (s i) n)) fun b hb e => h.1 b hb fun j hj => ?_
  obtain rfl | ne := eq_or_ne j i
  · have := iso a ha b hb
    rw [form, Fintype.sum_eq_single j fun l ne => by by_cases x : l ∈ J <;> simp [f, s l, e l, x, ne]] at this
    exact (by simpa [f] using this : _ ∨ _).resolve_left n
  · exact e j (by simp [ne, hj])

theorem exists_forms {M : Type} [AddCommGroup M] [Module k M] [FiniteDimensional k M] [Nonempty ι] (f : ι → M →ₗ[k] k) {U : Submodule k M}
    (z : ∀ i, ∀ a ∈ U, f i a = 0) (r : ℕ) : ∀ V, U ≤ V → finrank k V ≤ finrank k U + r →
    ∃ l : Fin r → ι, ∀ a ∈ V, (∀ j, f (l j) a = 0) → ∀ i, f i a = 0 := by
  induction r with
  | zero => exact fun V le d => ⟨Fin.elim0, fun a h _ i => z i a (Submodule.eq_of_le_of_finrank_le le d ▸ h)⟩
  | succ r ih =>
    intro V le d
    by_cases! h : ∀ i, V ≤ LinearMap.ker (f i)
    · exact ⟨Classical.arbitrary _, fun a x _ i => h i x⟩
    obtain ⟨i, h⟩ := h
    have := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 h)
    obtain ⟨l, hl⟩ := ih (V ⊓ LinearMap.ker (f i)) (le_inf le (z i)) (by omega)
    exact ⟨Fin.cons i l, fun a x e => hl a ⟨x, e 0⟩ (e ·.succ)⟩

theorem exists_avg (i2 : H.index = 2) {σ} (hσ : σ ∉ H) {χ : G →* k} (hχ : ∀ g ∈ H, χ g = 1) {v : P ⊕ P → G → k} (f : IsFn H (Q.disjSum Q) v) :
    ∃ a, eqv Q χ a = v + χ σ • act σ v := by
  have f' := f.add ((f.act σ).smul (χ σ))
  refine ⟨_, eq_eqv f' fun g => ?_⟩
  by_cases hg : g ∈ H
  · rw [hχ g hg, one_smul, f'.act_eq hg]
  have mul (a b) : χ a • act a (χ b • act b v) = χ (a * b) • act (a * b) v := by ext; simp [mul_assoc]
  have one {a b} (x : a ∉ H) (y : b ∉ H) : χ (a * b) • act (a * b) v = v := by
    have := (H.mul_mem_iff_of_index_two i2).2 (iff_of_false x y)
    rw [hχ _ this, one_smul, f.act_eq this]
  have := mul σ (σ⁻¹ * g)
  rw [one (by simpa) hg, mul_inv_cancel_left] at this
  change χ g • (act g v + act g (χ σ • act σ v)) = _
  rw [smul_add, mul, one hg hσ, this, add_comm]

theorem finrank_branches (i2 : H.index = 2) (two : (2 : k) ≠ 0) {σ} (hσ : σ ∉ H) {χ ψ : G →* k} (hχ : ∀ g ∈ H, χ g = 1) (hψ : ∀ g ∈ H, ψ g = 1)
    (e : ψ σ = -χ σ) (M : Submodule k (P ⊕ P → G → k)) (h : ∀ v ∈ M, IsFn H (Q.disjSum Q) v ∧ act σ v ∈ M) :
    finrank k M ≤ finrank k (M.comap (eqv Q χ)) + finrank k (M.comap (eqv Q ψ)) := by
  refine le_trans (Submodule.finrank_mono fun v hv => ?_) ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add (Submodule.finrank_map_le (eqv Q χ) _) (Submodule.finrank_map_le (eqv Q ψ) _)))
  rw [← Submodule.smul_mem_iff _ two, show (2 : k) • v = v + χ σ • act σ v + (v + ψ σ • act σ v) by rw [e]; module,
    Submodule.map_comap_eq, Submodule.map_comap_eq]
  apply Submodule.add_mem_sup <;> exact ⟨exists_avg i2 hσ ‹_› (h v hv).1, add_mem hv (M.smul_mem _ (h v hv).2)⟩

variable [Algebra A k] [Algebra A' k]

variable (H Q) in
def part (W : Bundle u P G) (χ : G →* k) := (W.sec k H Q k).comap (eqv Q χ)

theorem exists_cut {W : Bundle u P G} (h : W.SplitOn B N Q T) (lv : Lives u m T k) (nb : N ≤ B) (bh : B ≤ H) {χ : G →* k} (hχ : ∀ g ∈ H, χ g = 1)
    {V} (le : part H Q W χ ≤ V) (d : finrank k V ≤ finrank k (part H Q W χ) + r) :
    ∃ l : Fin r → _, (∀ i, Annihilates W N Q m (l i)) ∧ ∀ a ∈ V, (∀ i, pair (l i) (eqv Q χ a) = 0) → W.Mem B Q (eqv Q χ a) := by
  have : Nonempty {z // Annihilates W N Q m z} := ⟨0, by simp [Annihilates]⟩
  let f (z : {z // Annihilates W N Q m z}) : (Q ⊕ Q → k) →ₗ[k] k := ∑ i, blk χ z.1 i • LinearMap.proj i
  have e (z a) : f z a = pair z.1 (eqv Q χ a) := by simp [f, pair_eqv]
  obtain ⟨l, hl⟩ := exists_forms f (fun z a x => (e z a).trans (pair_mem h lv z.2 (Mem.mono x le_rfl (nb.trans bh)))) r V le d
  simp only [e] at hl
  exact ⟨(l ·), (l · |>.2), fun a x z => h.mem_of_isFn lv nb le_rfl
    (mem_of_annihilates h lv (isFn_eqv fun g x => hχ g (bh (nb x))) fun w y => hl a x z ⟨w, y⟩) (isFn_eqv fun g x => hχ g (bh x))⟩

variable {Y Z : Bundle u P G} {W : Bool → Bundle u' P G}

variable (H B Q r Y Z W) in
structure Fib [DecidableEq P] (χ : G →* k) : Prop where
  two : (2 : k) ≠ 0
  sup : ∀ s, Y.sec k H Q k = (W s).sec k H Q k ⊔ (W !s).sec k H Q k
  inf : ∀ s, Z.sec k B Q k = (W s).sec k B Q k ⊓ (W !s).sec k B Q k
  inj : Y.sec k H Q k ⊓ Z.sec k B Q k ≤ Z.sec k H Q k
  desc : ∀ v ∈ Y.sec k B Q k, (∀ g, χ g • act g v - v ∈ Z.sec k B Q k) → ∃ a, eqv Q χ a ∈ Y.sec k H Q k ∧ eqv Q χ a - v ∈ Z.sec k B Q k
  rankY : finrank k (part H Q Y χ) = Q.card + r
  rankL : ∀ s, Q.card ≤ finrank k (part H Q (W s) χ)
  chart : ∀ s, ∃ J, ∀ a ∈ part H Q (W s) χ, (∀ i, a (sel J i) = 0) → a = 0

variable [Algebra A A']

theorem mem_of_lat [IsScalarTower A A' k] {W : Bundle u' P G} (hu : algebraMap A A' u = u')
    (ZL : ∀ m, ∀ w ∈ Z.lat Q m, push (algebraMap A A') w ∈ W.lat Q m) {v : P ⊕ P → G → k} (h : Z.Mem B Q v) : W.Mem B Q v := by
  induction h with
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | @tens m w x a b c =>
    convert Mem.tens (x := x) (ZL m w a) (b.push (map_zero _)) (by rwa [← hu, ← map_pow, algebraMap_smul]) using 1
    ext; simp

theorem kill_of (h : Z.SplitOn B N Q T) {𝓧 : Set (Q ⊕ Q → G ⧸ N → A')}
    (d : ∀ z ∈ 𝓧, ∀ w ∈ Z.lat Q m, IsFn N (Q.disjSum Q) w → algebraMap A A' u ^ m ∣ pair z (push (algebraMap A A') w)) : Kill Z T m 𝓧 := by
  intro M _ _ _ _ v lv hv z hz
  obtain ⟨t, ht, E, hE⟩ := h.out m
  rw [← show t • push (lv.div ht) v = v by ext; simp, ← hE.op_eq lv.kill (hv.push _), op_apply, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨c, e⟩ := d z hz _ (hE.mem (delta A a)) (hE.isFn _)
  have (w : P ⊕ P → G → A) (x : M) : pair z (tens w x) = pair z (push (algebraMap A A') w) • x := by
    simp only [pair_apply, Finset.sum_smul, smul_assoc, push_apply, algebraMap_smul, tens_apply]
  rw [this, e, mul_smul, ← map_pow, algebraMap_smul, lv.kill]

theorem dvd_pair {z} (h : Annihilates Y N Q m z) (w) (a : w ∈ Y.lat Q m) (b : IsFn N (Q.disjSum Q) w) :
    algebraMap A A' u ^ m ∣ pair (fun i g => algebraMap A A' (z i g)) (push (algebraMap A A') w) := by
  simpa [pair_apply] using map_dvd (algebraMap A A') (h w a b)

variable [DecidableEq P] [Algebra A C] [Algebra A' C] [IsScalarTower A A' C] {η : G →* C}

theorem pair_univ (M : Submodule C (Q ⊕ Q → C)) (z : Q ⊕ Q → G ⧸ N → A) : pair z (eqv Q η fun i => M.mkQ (Pi.single i 1)) = 0 ↔ blk η z ∈ M := by
  simp only [pair_eqv, ← map_smul, ← map_sum, ← pi_eq_sum_univ']; simp

theorem Cuts.rows_le {N₀ : Subgroup G} [Fintype (G ⧸ N₀)] {𝓧 : Set (Q ⊕ Q → G ⧸ N₀ → A')} {M : Submodule C (Q ⊕ Q → C)} (c : Cuts (_ ⧸ M) Z N₀ 𝓧 η)
    (h : Z.SplitOn B N Q T) (lv : Lives u m T (_ ⧸ M)) (le : N ≤ N₀) (hη : ∀ g ∈ N₀, η g = 1) (x : ∀ z ∈ 𝓧, blk η z ∈ M) : rows Z N Q m η ≤ M :=
  Submodule.span_le.2 <| Set.image_subset_iff.2 fun z a => (pair_univ M z).1 <| pair_mem h lv a <|
    (c _ (isFn_eqv hη) (fun g => by rw [act_eqv, sub_self]; exact .zero) fun z a => (pair_univ M z).2 (x z a)).mono le_rfl le

theorem blk_map (z : ι → G ⧸ N → A) : blk η z = blk η fun i g => algebraMap A A' (z i g) := by ext; simp [blk]

theorem Fib.main {𝔭 : Ideal A'} [𝔭.IsPrime] {χ : G →* A'} {ψ : G →* 𝔭.ResidueField} (F : Fib H B Q r Y Z W ψ) (hψ : ∀ g, algebraMap A' _ (χ g) = ψ g)
    (hu : algebraMap A A' u = u') (up : u' ∈ 𝔭) (hT : ∀ t ∈ T, algebraMap A A' t ∉ 𝔭) (nb : N ≤ B) (bh : B ≤ H) (i2 : H.index = 2)
    (hχ : ∀ g ∈ H, χ g = 1) (sY : Y.SplitOn B N Q T) (sZ : Z.SplitOn B N Q T) (sW : ∀ s, (W s).SplitOn B N Q 𝔭.primeCompl) (ZY : Z ≤ Y)
    (ZL : ∀ s m, ∀ w ∈ Z.lat Q m, push (algebraMap A A') w ∈ (W s).lat Q m)
    (hm : algebraMap A' C (u' ^ m) = 0) (hC : ∀ t ∉ 𝔭, IsUnit (algebraMap A' C t)) (hη : ∀ g ∈ N, η g = 1)
    (nil : ∀ g, IsNilpotent (η g - algebraMap A' C (χ g))) :
    ∃ l : Bool → Fin r → _, (∀ s i, Annihilates (W s) N Q m (l s i)) ∧
      rows Z N Q m η ≤ rows Y N Q m η ⊔ ⨆ s, .span C (.range fun i => blk η (l s i)) ∧
      ∀ N₀, Y.SplitOn H N₀ Q T → N ≤ N₀ → N₀ ≤ H → (∀ g ∈ N₀, η g = 1) → ∃ x₀ : Fin (Q.card - r) → Q ⊕ Q → C, rows Y N Q m η ≤ .span C (.range x₀) ∧
        ∀ s (e : Q ≃ Fin (Q.card - r) ⊕ Fin r), ∃ J, IsUnit (complementaryMinor (.of fun q => (e q).elim x₀ fun i => blk η (l s i)) (sel J)) := by
  obtain rfl | m0 := eq_or_ne m 0
  · have : Subsingleton C := subsingleton_of_zero_eq_one (by simpa using hm.symm)
    exact ⟨0, by simp [Annihilates], (Subsingleton.elim _ _).le, fun _ _ _ _ _ => ⟨0, (Subsingleton.elim _ _).le, fun _ _ => ⟨∅, isUnit_of_subsingleton _⟩⟩⟩
  subst hu
  have down {E : Type} [AddCommGroup E] [Module A E] [Module A' E] [IsScalarTower A A' E] (h : Lives (algebraMap A A' u) m 𝔭.primeCompl E) : Lives u m T E :=
    ⟨by simpa [← map_pow] using h.kill, fun t ht => by simpa using h.bij _ (hT t ht)⟩
  have lk : Lives (algebraMap A A' u) m 𝔭.primeCompl 𝔭.ResidueField := .of_algebra 𝔭.ResidueField (by simp [up, m0]) (by simp)
  have lC (M : Submodule C (Q ⊕ Q → C)) : Lives u m T (_ ⧸ M) := down (.of_algebra C hm hC)
  have ψ1 (g) (h : g ∈ H) : ψ g = 1 := by rw [← hψ, hχ g h, map_one]
  have sm (g) (v : P ⊕ P → G → 𝔭.ResidueField) : χ g • v = ψ g • v := by rw [← hψ, algebraMap_smul]
  choose l an cut using fun s => exists_cut (r := r) (V := part H Q Y ψ) (sW s) lk nb bh ψ1 (Submodule.comap_mono (le_sup_left.trans (F.sup s).ge))
    (F.rankY.trans_le (Nat.add_le_add_right (F.rankL s) r))
  refine ⟨l, an, ?_, fun N₀ s₀ le lh η₀ => ?_⟩
  · refine (Cuts.lift (𝓧 := (fun z i g => algebraMap A A' (z i g)) '' {z | Annihilates Y N Q m z} ∪ .range (uncurry l))
      (fun lv v f e z => ?_) sZ (kill_of sZ ?_) nb (fun g x => hχ g (bh x)) hT hC (lC _) nil).rows_le sZ (lC _) le_rfl hη ?_
    · simp only [sm] at e
      obtain ⟨a, ha, d⟩ := F.desc v (sY.mem_of_isFn lv nb le_rfl (mem_of_annihilates sY lv (f.mono nb le_rfl)
        fun x hx => pair_map.symm.trans (z _ (.inl ⟨x, hx, rfl⟩))) f) e
      have this (s) := cut s a ha fun i => by
        have := pair_mem (sW s) lk (an s i) (Mem.mono ((F.inf s).le d).1 le_rfl nb)
        rwa [map_sub, z (l s i) (.inr ⟨(s, i), rfl⟩), sub_zero] at this
      exact (Submodule.sub_mem_iff_right _ ((F.inf true).ge ⟨this _, this _⟩)).1 d
    · rintro _ (⟨z, h, rfl⟩ | ⟨⟨s, i⟩, rfl⟩) w a b
      exacts [dvd_pair h w (ZY _ _ a) b, an s i _ (ZL s m w a) (b.push (map_zero _))]
    · rintro _ (⟨z, h, rfl⟩ | ⟨⟨s, i⟩, rfl⟩)
      exacts [Submodule.mem_sup_left (Submodule.subset_span ⟨z, h, blk_map z⟩),
        Submodule.mem_sup_right (Submodule.mem_iSup_of_mem s (Submodule.subset_span ⟨i, rfl⟩))]
  have := s₀.finiteIndex
  let _ := Fintype.ofFinite (G ⧸ N₀)
  obtain ⟨x, ax, cx⟩ := exists_cut (r := Q.card - r) s₀ (down lk) lh le_rfl ψ1 le_top (by rw [F.rankY]; simp; omega)
  refine ⟨fun i => blk η (x i), (Cuts.lift (𝓧 := .range fun n i g => algebraMap A A' (x n i g)) (fun lv v f e z => ?_) s₀
    (kill_of s₀ (Set.forall_mem_range.2 fun n => dvd_pair (ax n))) lh hχ hT hC (lC _) nil).rows_le sY (lC _) le η₀
    (Set.forall_mem_range.2 fun n => Submodule.subset_span ⟨n, blk_map _⟩), fun s e => ?_⟩
  · obtain ⟨σ, hσ, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.1 i2
    obtain ⟨a, ha⟩ := exists_avg i2 hσ ψ1 f
    replace ha : eqv Q ψ a = v + v + (χ σ • act σ v - v) := by rw [ha, sm]; abel
    have := cx a trivial fun n => by
      rw [ha, map_add, map_add, pair_mem s₀ lv (ax n) ((e σ).mono le_rfl lh), ← pair_map (A' := A'), z _ ⟨n, rfl⟩]; simp
    refine ((Y.sec 𝔭.ResidueField H Q _).smul_mem_iff F.two).1 ?_
    rw [two_smul, eq_sub_of_add_eq ha.symm]
    exact this.sub (e σ)
  obtain ⟨J, hJ⟩ := F.chart s
  have un := hC (complementaryMinor (.of fun q => (e q).elim (fun i => blk χ (x i)) fun i => blk χ (l s i)) (sel J)) fun h => by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_complementaryMinor] at h
    obtain ⟨a, n, z⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have row (i) := congrFun z (.inr (e.symm i))
    have y := cx a trivial fun i => by
      simpa [pair_eqv, Matrix.mulVec, dotProduct, blk, Algebra.smul_def, hψ, ← IsScalarTower.algebraMap_apply] using row (.inl i)
    have w := cut s a y fun i => by simpa [pair_eqv, Matrix.mulVec, dotProduct, blk, Algebra.smul_def, hψ] using row (.inr i)
    refine n (hJ a ?_ fun i => (congrFun (Matrix.one_mulVec a) _).symm.trans (congrFun z (.inl i)))
    obtain ⟨b, hb, c, hc, eq⟩ := Submodule.mem_sup.1 ((F.sup s).le y)
    rw [part, Submodule.mem_comap, ← eq]
    exact Mem.add hb (mem_of_lat rfl (ZL s) (F.inj ⟨(F.sup s).ge (Submodule.mem_sup_right hc),
      (F.inf s).ge ⟨eq_sub_of_add_eq' eq ▸ w.sub (Mem.mono hb le_rfl bh), Mem.mono hc le_rfl bh⟩⟩))
  have := isLocalHom_of_le_jacobson_bot (nilradical C) Ideal.radical_le_jacobson
  have c (g) := (Ideal.Quotient.eq (I := nilradical C)).2 (nil g)
  refine ⟨J, .of_map (Ideal.Quotient.mk (nilradical C)) _ ?_⟩
  convert un.map (Ideal.Quotient.mk (nilradical C)) using 1
  simp only [map_complementaryMinor]
  congr 1
  ext q i
  rcases h : e q with n | n <;> simp [h, blk, Algebra.smul_def, c, ← IsScalarTower.algebraMap_apply]

end ArtinSoluble.L.Rep.Free
