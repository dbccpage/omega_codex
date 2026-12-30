import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.GlobalStatement
import Mathlib.Combinatorics.Enumerative.Composition
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.Padding
section
open NumberField Matrix
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
section ind
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem mem_parabolicInducedSpace {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ} {f} :
    f ∈ ParabolicInducedSpace β π z ↔
      f ∈ SymplecticTransfer.Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact ⟨fs_zero, fun l p g _ => by simp⟩
  | add x y _ _ a b => exact ⟨fs_add a.1 b.1, fun l p g h => by
      simp [a.2 l p g h, b.2 l p g h]⟩
  | smul c x _ a => exact ⟨fs_smul c a.1, fun l p g h => by
      simp [a.2 l p g h, smul_comm c]⟩
theorem rightInvariant_parabolicInducedSpace (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z) : SymplecticTransfer.IsRightInvariantSpace (ParabolicInducedSpace β π z) :=
  fun h f hf => by
    rw [mem_parabolicInducedSpace] at hf ⊢
    exact ⟨smooth_rightTranslate h hf.1, fun l p g e => by simpa [SymplecticTransfer.rt, mul_assoc] using hf.2 l p (g * h) e⟩
theorem smooth_of_mem_parabolicInducedSpace {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z} : ∀ f ∈ ParabolicInducedSpace β π z, SymplecticTransfer.FSmooth f :=
  fun _ hf => (mem_parabolicInducedSpace.1 hf).1
theorem pi_eq (𝔣 : SymplecticTransfer.Fam n v) (z) : 𝔣.InducedFamilySpace z = ParabolicInducedSpace 𝔣.β (fun i => squareIntegrableRep (𝔣.δ i)) z := rfl
theorem rightInvariant_inducedFamily (𝔣 : SymplecticTransfer.Fam n v) (z) : SymplecticTransfer.IsRightInvariantSpace (𝔣.InducedFamilySpace z) := pi_eq 𝔣 z ▸ rightInvariant_parabolicInducedSpace _ _ z
theorem smooth_of_mem_inducedFamily (𝔣 : SymplecticTransfer.Fam n v) (z) : ∀ f ∈ 𝔣.InducedFamilySpace z, SymplecticTransfer.FSmooth f :=
  smooth_of_mem_parabolicInducedSpace (β := 𝔣.β) (π := fun i => squareIntegrableRep (𝔣.δ i))
theorem tw_zero {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) : ρ.tw 0 = ρ := by
  cases ρ
  simp only [Rp.tw]
  congr
  ext g y; simp
theorem sq_good {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SymplecticTransfer.SqInt v ι) : (squareIntegrableRep δ).Good :=
  ⟨δ.smooth, δ.irr⟩
theorem exists_whittaker_map_surjective {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle} {𝔣 : SymplecticTransfer.Fam n v} (hJ : SymplecticTransfer.InJac 𝔣 ψ) (z) :
    ∃ S : (GLv (Fin n) v → 𝔣.Y) →ₗ[ℂ] (GLv (Fin n) v → ℂ), (𝔣.InducedFamilySpace z).map S = 𝔣.FamilyWhittakerModel ψ z ∧
      (∀ g f, S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (S f)) ∧ ∃ f ∈ 𝔣.InducedFamilySpace z, S f ≠ 0 := by
  obtain ⟨Λ, h, -⟩ := hJ
  obtain ⟨h1, ⟨ξ, hξ, h2⟩, h3⟩ := h z
  let S : (GLv (Fin n) v → 𝔣.Y) →ₗ[ℂ] (GLv (Fin n) v → ℂ) :=
    LinearMap.pi fun a => (Λ z).comp (rtR _ _ a)
  have hS : ∀ f a, S f a = Λ z (SymplecticTransfer.rt a f) := fun _ _ => rfl
  refine ⟨S, le_antisymm ?_ (Submodule.span_le.2 ?_), fun g f => ?_, ξ, hξ, fun e => h2 ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span ⟨Λ z, h1, f, hf, rfl⟩
  · rintro _ ⟨Λ', a, f, hf, rfl⟩
    obtain ⟨c, hc⟩ := h3 Λ' a
    refine ⟨c • f, Submodule.smul_mem _ c hf, ?_⟩
    rw [map_smul]; funext a
    rw [hc _ (rightInvariant_inducedFamily _ z a f hf)]; rfl
  · funext a; rw [hS, rightTranslate_rightTranslate₂]; rfl
  · have := congrFun e 1
    rwa [hS, rt_one] at this
end ind
variable {W : AutomorphicData} {R : LLC W} {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ}
theorem RealAt.sum {φ : (W.loc K (.inl v)).Par} {𝔣 : SymplecticTransfer.Fam n v} {z} (h : RealAt R φ 𝔣 z) :
    ∑ i, R.rec' ((squareIntegrableRep (𝔣.δ i)).tw (z i)) = φ := by
  obtain ⟨a, x, h1, h2, rfl⟩ := h
  refine Finset.sum_congr rfl fun i _ => ?_
  have := R.tw (squareIntegrableRep (𝔣.δ i)) (x i) 0 (sq_good _)
  rw [add_zero, tw_zero, h1] at this
  rw [h2, this]; simp [shift]
theorem unr_sum {l : Loc} {α : Type} [Fintype α] {f : α → l.Par} : Unr (∑ i, f i) ↔ ∀ i, Unr (f i) := by
  simp only [Unr, Multiset.mem_sum]; aesop
theorem RealAt.unr {φ : (W.loc K (.inl v)).Par} {𝔣 : SymplecticTransfer.Fam n v} {z} (h : RealAt R φ 𝔣 z)
    (H : (W.loc K (.inl v)).Laws) (u : Unr φ) : 𝔣.Unr := by
  obtain ⟨a, x, h1, h2, rfl⟩ := h
  have ua : ∀ i, (W.loc K (.inl v)).unr (a i) := fun i =>
    unr_sum.1 u i (a i, x i) (Multiset.mem_singleton_self _)
  refine ⟨fun b c e => ?_, fun i => (R.cft _ _ (sq_good _) (h1 i) (ua i)).1⟩
  have d := R.dim _ (sq_good (𝔣.δ (𝔣.β.blk c)))
  rw [h1] at d
  simp only [parameterDim, Multiset.map_singleton, Multiset.sum_singleton, (H.unr_dim _ (ua _)).1] at d
  exact congrArg Subtype.val
    (Fintype.card_le_one_iff.1 d.ge (⟨b, e⟩ : 𝔣.β.B (𝔣.β.blk c)) ⟨c, rfl⟩)
theorem RealAt.unr' {φ : (W.loc K (.inl v)).Par} {𝔣 : SymplecticTransfer.Fam n v} {z} (h : RealAt R φ 𝔣 z)
    (u : 𝔣.Unr) : Unr φ := by
  rw [← h.sum, unr_sum]
  intro i
  have := (𝔣.δ i).irr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : (𝔣.δ i).V)
  exact (R.sph _ _ (sq_good _)).2 ⟨y, hy, fun k hk => by
    show (𝔣.δ i).π k y = y
    rw [u.2 i k hk]; rfl⟩
theorem unlinked_of_tempered {l : Loc} {φ : l.Par} (h : IsTemperedParameter₂ φ) : Unlinked φ := by
  rintro a ha b hb ⟨-, k, k1, -, e, k3⟩
  rw [h a ha, h b hb] at e
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k3 : (l.len a.1 : ℝ) < k + l.len b.1 := by exact_mod_cast k3
  linarith
end AutomorphicComparison
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
theorem stSecond : StSecond := by
  intro W R K v n ψ φ 𝔣 z β π y T H hr hz hJ hπ ⟨t1, t2, f0, hf0, t3⟩
  obtain ⟨S, s1, s2, -⟩ := exists_whittaker_map_surjective hJ z
  have m : ∀ f ∈ 𝔣.InducedFamilySpace z, S f ∈ 𝔣.FamilyWhittakerModel ψ z := fun f hf => s1 ▸ Submodule.mem_map_of_mem hf
  have hP : SymplecticTransfer.IsRightInvariantSpace (𝔣.InducedFamilySpace z) := rightInvariant_inducedFamily _ z
  have u1 : ∀ f ∈ 𝔣.InducedFamilySpace z, T.comp S f ∈ ParabolicInducedSpace β π y := fun f hf => t1 _ (m f hf)
  have u2 : ∀ g, ∀ f ∈ 𝔣.InducedFamilySpace z, T.comp S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (T.comp S f) := fun g f hf => by
    simp only [LinearMap.comp_apply]; rw [s2, t2 g _ (m f hf)]
  have u3 : ∃ f ∈ 𝔣.InducedFamilySpace z, T.comp S f ≠ 0 := by
    rw [← s1] at hf0
    obtain ⟨f, hf, rfl⟩ := hf0
    exact ⟨f, hf, t3⟩
  have a : sup (∑ i, R.rec' ((π i).tw (y i))) = sup φ := by
    obtain ⟨ρ, g, q1, q2⟩ := common hP smooth_of_mem_parabolicInducedSpace _ u1 u2 u3
    rw [← R.supp β π y ρ hπ g q2, ← hr.sum]
    exact R.supp 𝔣.β _ z ρ (fun i => sq_good _) g q1
  refine ⟨a, fun u hs => ?_, fun u => ?_⟩
  · have u' : Unr (∑ i, R.rec' ((π i).tw (y i))) :=
      unr_sum.2 fun i => (R.sph _ _ (hπ i)).2 (hs (hr.unr H u) i)
    rw [← H.sup_unr u', a, H.sup_unr u]
  · obtain ⟨z1, z2, z3⟩ := R.zelevinsky β π y hπ u
    have hQ := rightInvariant_parabolicInducedSpace β π y
    have g := good_sub hQ smooth_of_mem_parabolicInducedSpace z1 z2
    have e : (𝔣.InducedFamilySpace z).map (T.comp S) = ParabolicInducedSpace β π y := by
      refine (z2 _ ?_ (rightInvariant_map hP _ u2)).resolve_left fun e => ?_
      · rintro _ ⟨f, hf, rfl⟩; exact u1 f hf
      · obtain ⟨f, hf, h⟩ := u3
        exact h ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.mem_map_of_mem hf))
    rw [← z3 _ g (quo_self hQ), R.lang 𝔣 z _ hz g ((quo_self hQ).comp _ e u2), hr.sum]

theorem stConv : StConv := by
  intro W R K v n ψ φ 𝔣 z β π y H hr hJ hπ ht hs
  obtain ⟨S, s1, s2, f0, hf0, s3⟩ := exists_whittaker_map_surjective hJ z
  have hP : SymplecticTransfer.IsRightInvariantSpace (𝔣.InducedFamilySpace z) := rightInvariant_inducedFamily _ z
  have hQ := rightInvariant_parabolicInducedSpace β π y
  obtain ⟨z1, z2, z3⟩ := R.zelevinsky β π y hπ (hs ▸ unlinked_of_tempered ht)
  obtain ⟨w1, w2, w3⟩ := R.zelevinsky 𝔣.β (fun i => squareIntegrableRep (𝔣.δ i)) z (fun i => sq_good _)
    (hr.sum ▸ unlinked_of_tempered ht)
  have gQ := good_sub hQ smooth_of_mem_parabolicInducedSpace z1 z2
  have gP := good_sub hP (smooth_of_mem_inducedFamily _ z) w1 w2
  obtain ⟨e, he⟩ := R.inj _ _ gP gQ (by
    rw [z3 _ gQ (quo_self hQ), hs, ← hr.sum]; exact w3 _ gP (quo_self hP))
  have hk : LinearMap.ker (S.comp (𝔣.InducedFamilySpace z).subtype) = ⊥ := by
    rcases w2 (𝔣.InducedFamilySpace z ⊓ LinearMap.ker S) inf_le_left (fun g f hf => ⟨hP g f hf.1, by
      have : S f = 0 := hf.2
      show S _ = 0
      rw [s2, this]; rfl⟩) with h | h
    · refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2 (Subtype.ext ?_)
      exact (Submodule.mem_bot ℂ).1 (h ▸ ⟨f.2, hf⟩)
    · have : f0 ∈ 𝔣.InducedFamilySpace z ⊓ LinearMap.ker S := h.ge hf0
      exact absurd this.2 s3
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  have hG' : ∀ p : 𝔣.InducedFamilySpace z, G (S p.1) = p := fun p => LinearMap.congr_fun hG p
  let e' : 𝔣.InducedFamilySpace z ≃ₗ[ℂ] ParabolicInducedSpace β π y := e
  have ob : ∀ w ∈ 𝔣.FamilyWhittakerModel ψ z, ∃ p : 𝔣.InducedFamilySpace z, S p.1 = w := fun w hw => by
    rw [← s1] at hw
    obtain ⟨f, hf, rfl⟩ := hw
    exact ⟨⟨f, hf⟩, rfl⟩
  have m : ∀ f ∈ 𝔣.InducedFamilySpace z, S f ∈ 𝔣.FamilyWhittakerModel ψ z := fun f hf => s1 ▸ Submodule.mem_map_of_mem hf
  let T := (ParabolicInducedSpace β π y).subtype.comp (e'.toLinearMap.comp G)
  have hT : ∀ p : 𝔣.InducedFamilySpace z, T (S p.1) = (e' p).1 := fun p => congrArg (fun q => (e' q).1) (hG' p)
  refine ⟨T, fun w _ => (e' (G w)).2, fun h w hw => ?_, fun w hw h0 => ?_, fun x hx => ?_, fun h => ?_,
    fun u i => ?_⟩
  · obtain ⟨p, rfl⟩ := ob w hw
    rw [← s2, hT p]
    exact (hT ((invariantSubrepresentation _ hP).π h p)).trans (congrArg Subtype.val (he h p))
  · obtain ⟨p, rfl⟩ := ob w hw
    rw [hT] at h0
    have : p = 0 := e'.map_eq_zero_iff.1 (Subtype.ext h0)
    rw [this]; simp
  · refine ⟨S (e'.symm ⟨x, hx⟩).1, m _ (Subtype.property _), ?_⟩
    rw [hT]; simp
  · exact s3 ((Submodule.mem_bot ℂ).1 (h ▸ m f0 hf0))
  · exact (R.sph _ _ (hπ i)).1 (unr_sum.1 (hs ▸ hr.unr' u) i)
end AutomorphicComparison
end
end
section
open Finset Filter
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
theorem sum_sing {α ι : Type} [Fintype ι] (f : ι → α) :
    ∑ i, ({f i} : Multiset α) = univ.val.map f := (Multiset.bind_singleton univ.val f)
theorem exists_blocks {α : Type} {n : ℕ} (φ : Multiset α) (d : α → ℕ) (x : α → ℝ)
    (hd : ∀ a ∈ φ, 0 < d a) (hn : (φ.map d).sum = n) : ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → α),
    φ = ∑ i, {a i} ∧ (∀ i, Fintype.card (β.B i) = d (a i)) ∧ Antitone fun i => x (a i) := by
  classical
  obtain ⟨l, hl, hp⟩ : ∃ l : List α, (l : Multiset α) = φ ∧ l.Pairwise fun a b => x b ≤ x a := by
    refine ⟨φ.toList.mergeSort fun a b => decide (x b ≤ x a), ?_, ?_⟩
    · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Multiset.coe_toList]
    · have := List.pairwise_mergeSort (le := fun a b => decide (x b ≤ x a))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h2.trans h1)
        (fun a b => by simpa using le_total _ _) φ.toList
      simpa using this
  subst hl
  let c : Composition n := ⟨l.map d, fun hi => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi; exact hd a ha, by simpa using hn⟩
  have hlen : c.length = l.length := by simp [c, Composition.length]
  let a : Fin c.length → α := fun i => l.get (i.cast hlen)
  have hb : ∀ i, c.blocksFun i = d (a i) := fun i => by simp [c, a, Composition.blocksFun]
  have mono : Monotone c.index := fun j j' h => by
    by_contra hc
    have h1 := c.lt_sizeUpTo_index_succ j'
    have h2 := c.sizeUpTo_index_le j
    have h3 : c.sizeUpTo (c.index j').succ ≤ c.sizeUpTo (c.index j) :=
      c.monotone_sizeUpTo (by have := not_le.1 hc; simp only [Fin.val_succ]; omega)
    have : (j : ℕ) ≤ j' := h
    omega
  refine ⟨⟨c.length, c.index, mono, fun i => ⟨_, c.index_embedding i ⟨0, c.one_le_blocksFun i⟩⟩⟩, a, ?_,
    fun i => ?_, fun i j h => ?_⟩
  · have : List.ofFn a = l := by
      apply List.ext_get <;> simp [a, hlen]
    rw [← this, ← Fin.univ_val_map]
    exact (sum_sing a).symm
  · rw [← hb]
    refine (Fintype.card_congr (Equiv.ofBijective (fun j : Fin (c.blocksFun i) =>
      (⟨c.embedding i j, c.index_embedding i j⟩ : {j // c.index j = i})) ⟨fun j j' e => ?_, fun j => ?_⟩)).symm.trans
      (Fintype.card_fin _)
    · exact (c.embedding i).injective (congrArg Subtype.val e)
    · obtain ⟨k, hk⟩ := c.mem_range_embedding_iff'.2 j.2.symm
      exact ⟨k, Subtype.ext hk⟩
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_get.1 hp _ _ h

variable {W : AutomorphicData} (R : LLC W) {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ}
theorem exists_fam (H : (W.loc K (.inl v)).Laws) (φ : (W.loc K (.inl v)).Par) (h : parameterDim φ = n) :
    ∃ (𝔣 : SymplecticTransfer.Fam n v) (z : Fin 𝔣.β.r → ℂ), RealAt R φ 𝔣 z ∧ Antitone fun i => (z i).re := by
  obtain ⟨β, a, e, hc, hx⟩ := exists_blocks φ (fun a => (W.loc K _).dim a.1) Prod.snd
    (fun a _ => H.dim_pos a.1) h
  choose δ hδ using fun i => R.sq (ι := β.B i) (a i).1 (hc i)
  exact ⟨⟨β, δ⟩, fun i => (a i).2, ⟨fun i => (a i).1, fun i => (a i).2, hδ, fun _ => rfl, e⟩,
    by simpa using hx⟩
variable {R} {φ : (W.loc K (.inl v)).Par} {𝔣 : SymplecticTransfer.Fam n v} {z : Fin 𝔣.β.r → ℂ}
theorem good_sq {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SymplecticTransfer.SqInt v ι) : (squareIntegrableRep δ).Good :=
  ⟨δ.smooth, δ.irr⟩
theorem mem_sum_sing {α ι : Type} [Fintype ι] {f : ι → α} {a} : a ∈ ∑ i, ({f i} : Multiset α) ↔ ∃ i, a = f i := by
  simp [Multiset.mem_sum]
theorem RealAt.re_mem (h : RealAt R φ 𝔣 z) (i) : ∃ a ∈ φ, (z i).re = a.2 := by
  obtain ⟨a, x, -, h2, rfl⟩ := h
  exact ⟨_, mem_sum_sing.2 ⟨i, rfl⟩, by simp [h2]⟩
theorem RealAt.unrSat (H : (W.loc K (.inl v)).Laws) (hq : (W.loc K (.inl v)).q = qv v) (h : RealAt R φ 𝔣 z)
    (u : Unr φ) : 𝔣.Unr ∧ ∃ χ, 𝔣.IsSat χ ∧ sat φ = univ.val.map (𝔣.y χ z) := by
  obtain ⟨a, x, h1, h2, rfl⟩ := h
  have ua : ∀ i, (W.loc K (.inl v)).unr (a i) := fun i => u (a i, x i) (mem_sum_sing.2 ⟨i, rfl⟩)
  have c := fun i => R.cft _ _ (good_sq (𝔣.δ i)) (h1 i) (ua i)
  have inj : Function.Injective 𝔣.β.blk := fun j j' e => by
    have := R.dim _ (good_sq (𝔣.δ (𝔣.β.blk j')))
    rw [h1] at this
    simp only [parameterDim, Multiset.map_singleton, Multiset.sum_singleton, (H.unr_dim _ (ua _)).1] at this
    exact congrArg Subtype.val ((Fintype.card_le_one_iff.1 this.ge) ⟨j, e⟩ ⟨j', rfl⟩)
  refine ⟨⟨inj, fun i => (c i).1⟩, fun i => (W.loc K (.inl v)).ev (a i), fun i => (c i).2, ?_⟩
  have : univ.val.map (𝔣.y (fun i => (W.loc K (.inl v)).ev (a i)) z) = univ.val.map fun i =>
      (W.loc K (.inl v)).ev (a i) * (SymplecticTransfer.qv v : ℂ) ^ (-z i) := by
    conv_rhs => rw [← Finset.map_univ_equiv (Equiv.ofBijective _ ⟨inj, 𝔣.β.surj⟩)]
    rw [Finset.map_val, Multiset.map_map]; rfl
  rw [this, sat, sum_sing, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp [h2, hq, SymplecticTransfer.qv, qv]

theorem noPair {t : Fin n → ℂ} (h : NoPair (univ.val.map t)) (i j) (hij : i ≤ j) : t i * t j ≠ 1 := by
  classical
  have hi : t i ∈ univ.val.map t := Multiset.mem_map_of_mem _ (mem_univ i)
  rcases hij.eq_or_lt with rfl | hij
  · exact h.1 _ hi
  · refine h.2 _ hi _ ?_
    have : univ.val = i ::ₘ (univ.erase i).val := by
      rw [Finset.erase_val, Multiset.cons_erase (mem_univ i)]
    rw [this, Multiset.map_cons]
    convert Multiset.mem_map_of_mem t (show j ∈ (univ.erase i).val from mem_erase.2 ⟨hij.ne', mem_univ j⟩)
    convert Multiset.erase_cons_head _ _

theorem spread_mono {L L' : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) (hl : L' ≤ L) : Spread L' lam :=
  ⟨h.1, h.2.1, fun ε a b => le_trans (by exact_mod_cast hl) (h.2.2 ε a b)⟩
theorem tau_tempered_at_finite_place (gf : GalFacts W) (l11 : TwistFamilyLocalParameters W) {lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : TotallyRealFieldFinitePlace K}
    (hp : (2 * n + 1).Prime) (hv : Dv v₀ 2) (hs : ∀ w, Spread 1 (lam w)) {τ} (hτ : τ ∈ W.T K n lam v₀)
    (v : TotallyRealFieldFinitePlace K) : IsTemperedAt τ (.inl v) := by
  obtain ⟨h1, h2, -, -, h5⟩ := l11 K n lam v₀ hp hv hs τ hτ
  have e : ∀ v, realPlaceExponents (W.par τ) v = symmetricWeights (lam v) := fun v => by
    rw [GlobalParameters₂.ps_eq, h5, Multiset.cons_bind, Multiset.bind_map, symmetricWeights, ← Multiset.singleton_add,
      ← Multiset.bind_singleton, ← Multiset.bind_singleton, ← Multiset.bind_add]
    congr 1
    · simp [GlobalParameters₂.ps1]
    · refine Multiset.bind_congr fun i _ => ?_
      have h0 := (hs v).2.1 i
      have : 2 * (lam v i - 1) + 2 = 2 * lam v i := by omega
      simp [GlobalParameters₂.ps1, this]
  exact (gf.auxiliaryCompatibilityDatum τ (h1 ▸ ⟨n, rfl⟩) (fun v => e v ▸ GlobalParameters₂.exists_nodup_int_symmetricWeights (hs v)) h2).2.1 v
end AutomorphicComparison
end
section
open NumberField IsDedekindDomain Filter Complex
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

theorem multiset_exists_fin_enumeration (M : Multiset ℂ) : ∃ (k : ℕ) (μ : Fin k → ℂ), k = M.card ∧ (∀ j, μ j ∈ M) ∧
    ∀ f : ℂ → ℂ, ∏ j, f (μ j) = (M.map f).prod := by
  obtain ⟨l, rfl⟩ : ∃ l : List ℂ, M = l := ⟨M.toList, by simp⟩
  exact ⟨l.length, l.get, by simp, by simp, fun f => by simp⟩

theorem exists_realLFactorInv_eq_prod_gammaReal (a : RI) : ∃ M : Multiset ℂ, M.card = a.dim ∧ (∀ μ ∈ M, 0 ≤ μ.re) ∧
    ∀ s, a.RealWeilLFactorInv s = (M.map fun μ => (Gammaℝ (s + μ))⁻¹).prod := by
  rcases a with a | a
  · refine ⟨{a.2 * I + a.1.toNat}, by simp [RI.dim], by simp, fun s => by simp [RI.RealWeilLFactorInv, add_assoc]⟩
  · refine ⟨{a.2 * I + ((a.1 : ℕ) : ℂ) / 2, a.2 * I + ((a.1 : ℕ) : ℂ) / 2 + 1}, by simp [RI.dim], ?_,
      fun s => ?_⟩
    · have : (0 : ℝ) ≤ ((a.1 : ℕ) : ℝ) / 2 := by positivity
      intro μ hμ
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hμ
      rcases hμ with rfl | rfl <;> simp <;> linarith
    · simp only [RI.RealWeilLFactorInv, ← Gammaℝ_mul_Gammaℝ_add_one, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_inv, add_assoc]

theorem exists_parameterLFactorInv_eq_prod_gammaReal (lf : LocalFacts W) (w : TotallyRealFieldInfinitePlace K) (φ : (W.loc K (.inr w)).Par) (B : ℝ)
    (h : ∀ a ∈ φ, |a.2| < B) : ∃ M : Multiset ℂ, M.card = parameterDim φ ∧ (∀ μ ∈ M, 0 < B + μ.re) ∧
    ∀ s, ParameterLFactorInv φ s = (M.map fun μ => (Gammaℝ (s + μ))⁻¹).prod := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp [ParameterLFactorInv]⟩
  | cons a φ ih =>
    obtain ⟨M, h1, h2, h3⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨N, g1, g2, g3⟩ := exists_realLFactorInv_eq_prod_gammaReal (W.re w a.1)
    have ha := abs_lt.1 (h a (Multiset.mem_cons_self _ _))
    refine ⟨N.map (fun μ : ℂ => (a.2 : ℂ) + μ) + M, ?_, fun μ hμ => ?_, fun s => ?_⟩
    · simp [parameterDim, g1, (lf.re_dim K w a.1).1] at h1 ⊢; exact h1
    · rcases Multiset.mem_add.1 hμ with hμ | hμ
      · obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.1 hμ
        have := g2 ν hν
        simp; linarith [ha.1]
      · exact h2 μ hμ
    · have := h3 s
      simp only [ParameterLFactorInv] at this ⊢
      simp only [Multiset.map_cons, Multiset.prod_cons, this, Multiset.map_add, Multiset.prod_add,
        Multiset.map_map, Function.comp_def]
      rw [lf.re_L, g3]; simp only [add_assoc]

theorem exists_parameterLFactorInv_eq_prod_finite (sh : LocalFactorShape W) (v : TotallyRealFieldFinitePlace K) (φ : (W.loc K (.inl v)).Par) (B : ℝ)
    (h : ∀ a ∈ φ, |a.2| < B) : ∃ M : Multiset ℂ, (∀ α ∈ M, ‖α‖ < (qv v : ℝ) ^ B) ∧
    ∀ s : ℂ, ParameterLFactorInv φ s = (M.map fun α => 1 - α * (qv v : ℂ) ^ (-s)).prod := by
  have hq : (1 : ℝ) < qv v := by have := two_le_qv₂ v; exact_mod_cast this
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp [ParameterLFactorInv]⟩
  | cons a φ ih =>
    obtain ⟨M, h2, h3⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨N, g2, g3⟩ := sh.fin K v a.1
    have ha := abs_lt.1 (h a (Multiset.mem_cons_self _ _))
    refine ⟨N.map (fun α => α * (qv v : ℂ) ^ (-(a.2 : ℂ))) + M, fun μ hμ => ?_, fun s => ?_⟩
    · rcases Multiset.mem_add.1 hμ with hμ | hμ
      · obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.1 hμ
        rw [norm_mul, norm_natCast_cpow_of_pos (by have := two_le_qv₂ v; omega)]
        calc ‖ν‖ * (qv v : ℝ) ^ (-(a.2 : ℂ)).re ≤ 1 * (qv v : ℝ) ^ (-(a.2 : ℂ)).re := by
              gcongr; exact g2 ν hν
          _ < _ := by
              rw [one_mul]; apply Real.rpow_lt_rpow_of_exponent_lt hq; simp; linarith [ha.1]
      · exact h2 μ hμ
    · have := h3 s
      simp only [ParameterLFactorInv] at this ⊢
      simp only [Multiset.map_cons, Multiset.prod_cons, this, g3, Multiset.map_add, Multiset.prod_add,
        Multiset.map_map, Function.comp_def, mul_assoc, ← cpow_add _ _ (residueCard_cast_ne_zero₇ v)]
      congr 3; ext α; congr 3; ring

def Mono (e : ℂ → ℂ) : Prop := ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, e s = c * (A : ℂ) ^ s
theorem Mono.mul {e e' : ℂ → ℂ} (h : Mono e) (h' : Mono e') : Mono fun s => e s * e' s := by
  obtain ⟨c, A, a1, a2, a3⟩ := h; obtain ⟨c', A', b1, b2, b3⟩ := h'
  refine ⟨c * c', A * A', mul_ne_zero a1 b1, mul_pos a2 b2, fun s => ?_⟩
  simp only []; rw [a3, b3, ofReal_mul, mul_cpow_ofReal_nonneg a2.le b2.le]; ring
theorem mono_one : Mono fun _ => 1 := ⟨1, 1, one_ne_zero, one_pos, by simp⟩
theorem mono_prod {α} (S : Finset α) (e : α → ℂ → ℂ) (h : ∀ a, Mono (e a)) :
    Mono fun s => ∏ a ∈ S, e a s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using mono_one
  | insert a S ha ih => simpa [Finset.prod_insert ha] using (h a).mul ih
theorem parameterEpsilon_monomial (lf : LocalFacts W) (sh : LocalFactorShape W) (v : Pl K) (φ : (W.loc K v).Par) :
    Mono (parameterEpsilon φ) := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨1, 1, one_ne_zero, one_pos, by simp [parameterEpsilon]⟩
  | cons a φ ih =>
    obtain ⟨c, A, h1, h2⟩ := sh.eps K v a.1
    have hA : (A : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have : Mono fun s => (W.loc K v).eps a.1 (s + a.2) := by
      refine ⟨c * (A : ℂ) ^ (a.2 : ℂ), A, ?_, h1, fun s => by simp only []; rw [h2, cpow_add _ _ hA]; ring⟩
      rw [← h2]; exact ((lf.laws K v).eps_diff _).2 _
    have e : parameterEpsilon (a ::ₘ φ) = fun s => (W.loc K v).eps a.1 (s + a.2) * parameterEpsilon φ s := by
      ext s; simp [parameterEpsilon]
    rw [e]; exact this.mul ih

theorem rf1 (lf : LocalFacts W) (sh : LocalFactorShape W) (v₀ : TotallyRealFieldFinitePlace K) (θ : W.Fam K) (B : ℝ)
    (h : ∀ v, ∀ a ∈ θ v, |a.2| < B) : ∃ LR : LocalFactorsTheory.LocalLFactorData, LR.Reg B ∧ LR.a = ∑ w, parameterDim (θ (.inr w)) ∧
      ∀ s, LR.inv s = ParameterLFactorInv (θ (.inl v₀)) s * ∏ w, ParameterLFactorInv (θ (.inr w)) s := by
  choose M h1 h2 h3 using fun w => exists_parameterLFactorInv_eq_prod_gammaReal lf w (θ (.inr w)) B (h _)
  obtain ⟨N, g2, g3⟩ := exists_parameterLFactorInv_eq_prod_finite sh v₀ (θ (.inl v₀)) B (h _)
  obtain ⟨k, μ, e1, e2, hμ⟩ := multiset_exists_fin_enumeration (∑ w, M w)
  obtain ⟨k', α, -, e3, hα⟩ := multiset_exists_fin_enumeration N
  have hq : (1 : ℝ) < qv v₀ := by have := two_le_qv₂ v₀; exact_mod_cast this
  refine ⟨⟨_, μ, _, α, fun _ => qv v₀⟩, ⟨fun j => ?_, fun j => ⟨hq, g2 _ (e3 j)⟩⟩, ?_, fun s => ?_⟩
  · obtain ⟨w, -, hw⟩ := (Multiset.mem_sum).1 (e2 j)
    exact h2 w _ hw
  · simp [h1, e1]
  · simp only [LocalFactorsTheory.LocalLFactorData.inv, g3, h3]
    rw [mul_comm]
    congr 1
    · exact hα fun α => 1 - α * (qv v₀ : ℂ) ^ (-s)
    · rw [hμ fun μ => (Gammaℝ (s + μ))⁻¹, ← Multiset.prod_sum]
      exact congrArg _ (map_sum (Multiset.mapAddMonoidHom _) _ _)

theorem exists_ramified_local_factors {W : AutomorphicData} (lf : LocalFacts W) (sh : LocalFactorShape W) {K : TotallyRealSubfield} (v₀ : TotallyRealFieldFinitePlace K) (θ : W.Fam K)
    (b : ℝ) (h : ∀ v, ∀ a ∈ θ v, |a.2| < b + 1) : ∃ (LR LRd : LocalFactorsTheory.LocalLFactorData) (eR : ℂ → ℂ),
    (LR.Reg (b + 1) ∧ LRd.Reg (b + 1) ∧ LR.a = LRd.a) ∧
    (∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, eR s = c * (A : ℂ) ^ s) ∧ ∀ s,
      LR.inv s = ParameterLFactorInv (θ (.inl v₀)) s * ∏ w, ParameterLFactorInv (θ (.inr w)) s ∧
      LRd.inv s = ParameterLFactorInv (dualFamily₂ θ (.inl v₀)) s * ∏ w, ParameterLFactorInv (dualFamily₂ θ (.inr w)) s ∧
      eR s = parameterEpsilon (θ (.inl v₀)) s * ∏ w, parameterEpsilon (θ (.inr w)) s := by
  obtain ⟨L, a1, a2, a3⟩ := rf1 lf sh v₀ θ _ h
  obtain ⟨L', b1, b2, b3⟩ := rf1 lf sh v₀ (dualFamily₂ θ) (b + 1) fun v a ha => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
    simpa using h v c hc
  refine ⟨L, L', _, ⟨a1, b1, ?_⟩, (parameterEpsilon_monomial lf sh _ (θ (.inl v₀))).mul
    (mono_prod _ _ fun w => parameterEpsilon_monomial lf sh _ (θ (.inr w))), fun s => ⟨a3 s, b3 s, rfl⟩⟩
  rw [a2, b2]; simp [dualFamily₂, (lf.laws _ _).parameterDim_dualParameter]
end AutomorphicComparison
end
end
section
open NumberField IsDedekindDomain Filter Complex Topology
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

open Classical in
theorem prod_split (v₀ : TotallyRealFieldFinitePlace K) {S : Finset (Pl K)} (h0 : .inl v₀ ∈ S) (h1 : ∀ w, .inr w ∈ S)
    (g : Pl K → ℂ) : ∏ v ∈ S, g v =
      (g (.inl v₀) * ∏ w, g (.inr w)) * ∏ v ∈ S.toLeft.erase v₀, g (.inl v) := by
  have e : S.toRight = Finset.univ := Finset.eq_univ_of_forall fun w => by simpa using h1 w
  conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.prod_disjSum, e,
    ← Finset.mul_prod_erase _ _ (Finset.mem_toLeft.2 h0)]
  ring
theorem ev_big (v₀ : TotallyRealFieldFinitePlace K) : ∀ᶠ S : Finset (Pl K) in atTop, .inl v₀ ∈ S ∧ ∀ w, .inr w ∈ S := by
  classical
  filter_upwards [eventually_ge_atTop (insert (.inl v₀) (Finset.univ.image Sum.inr) : Finset (Pl K))]
    with S hS
  exact ⟨hS (by simp), fun w => hS (by simp)⟩

theorem norm_lt {v : TotallyRealFieldFinitePlace K} {α s : ℂ} (h : ‖α‖ < (qv v : ℝ) ^ s.re) : ‖α * (qv v : ℂ) ^ (-s)‖ < 1 := by
  have hq : 0 < qv v := by have := two_le_qv₂ v; omega
  have hq' : (0 : ℝ) < qv v := by exact_mod_cast hq
  rw [norm_mul, norm_natCast_cpow_of_pos hq, neg_re, Real.rpow_neg hq'.le,
    mul_inv_lt_iff₀ (by positivity), one_mul]
  exact h
theorem parameterLFactorInv_ne_zero (sh : LocalFactorShape W) (v : TotallyRealFieldFinitePlace K) (φ : (W.loc K (.inl v)).Par) {s : ℂ}
    (h : ∀ a ∈ φ, |a.2| < s.re) : ParameterLFactorInv φ s ≠ 0 := by
  obtain ⟨M, h1, h2⟩ := exists_parameterLFactorInv_eq_prod_finite sh v φ _ h
  rw [h2]
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 h0
  have := norm_lt (h1 α hα)
  rw [← sub_eq_zero.1 e] at this; simp at this

theorem log_exists_hasSum_tracePow_exp_eq_inv_prod (M : Multiset ℂ) (X : ℂ) (h : ∀ α ∈ M, ‖α * X‖ < 1) : ∃ y,
    HasSum (fun k : ℕ => DirichletSeriesPositivity.trPow M (k + 1) * X ^ (k + 1) / (k + 1)) y ∧
      cexp y = ((M.map fun α => 1 - α * X).prod)⁻¹ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp [DirichletSeriesPositivity.trPow], by simp⟩
  | cons a M ih =>
    obtain ⟨y, h1, h2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha := h a (Multiset.mem_cons_self _ _)
    refine ⟨_, by
      convert (hasSum_taylorSeries_neg_log' ha).add h1 using 2 with k
      simp [DirichletSeriesPositivity.trPow, mul_pow]; ring, ?_⟩
    have : 1 - a * X ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at ha; simp at ha
    rw [exp_add, h2, exp_neg, exp_log this]; simp [mul_comm]

theorem parameterLFactorInv_unramified (lf : LocalFacts W) (sh : LocalFactorShape W) (v : TotallyRealFieldFinitePlace K) {φ : (W.loc K (.inl v)).Par}
    (u : Unr φ) (s : ℂ) : ParameterLFactorInv φ s = ((sat φ).map fun α => 1 - α * (qv v : ℂ) ^ (-s)).prod := by
  simp only [ParameterLFactorInv, sat, Multiset.map_map, Function.comp_def, lf.q_eq]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  rw [sh.unr K v _ (u a ha), mul_assoc, ofReal_natCast, ← cpow_add _ _ (residueCard_cast_ne_zero₇ v)]
  congr 3; ring

theorem eul_prod (lf : LocalFacts W) (sh : LocalFactorShape W) {θ : W.Fam K} {S : Finset (Pl K)} {s y : ℂ}
    (u : ∀ v, Sum.inl v ∉ S → Unr (θ (.inl v))) (hb : ∀ v, ∀ a ∈ θ v, |a.2| < s.re)
    (hy : HasSum (term (tr θ) S s) y) :
    HasProd (fun v : Out S => (ParameterLFactorInv (θ (.inl v.1)) s)⁻¹) (cexp y) := by
  have key : ∀ v : Out S, ∃ g, HasSum (fun k : ℕ => term (tr θ) S s (v, k)) g ∧
      cexp g = (ParameterLFactorInv (θ (.inl v.1)) s)⁻¹ := fun v => by
    have q2 : (2 : ℝ) ≤ qv v.1 := by exact_mod_cast two_le_qv₂ v.1
    obtain ⟨g, h1, h2⟩ := log_exists_hasSum_tracePow_exp_eq_inv_prod (sat (θ (.inl v.1))) ((qv v.1 : ℂ) ^ (-s)) fun α hα => norm_lt (by
      obtain ⟨a, ha, e⟩ := (lf.laws _ _).norm_sat (by rw [lf.q_eq]; linarith) (u _ v.2) hα
      rw [e, lf.q_eq]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith [(abs_lt.1 (hb _ a ha)).1]))
    refine ⟨g, ?_, by rw [h2, parameterLFactorInv_unramified lf sh _ (u _ v.2)]⟩
    convert h1 using 2 with k
    simp only [term, tr]
    rw [← cpow_nat_mul]; push_cast; congr 3; ring
  choose g h1 h2 using key
  have := (hy.prod_fiberwise h1).cexp
  convert this using 1
  ext v; exact (h2 v).symm

theorem euler (lf : LocalFacts W) (sh : LocalFactorShape W) (v₀ : TotallyRealFieldFinitePlace K) {θ : W.Fam K} {N : ℕ} {B : ℝ}
    (D : Datum N B θ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hL : IsLam θ 1 f) {s : ℂ}
    (hs : 1 + B < s.re) : f s * (ParameterLFactorInv (θ (.inl v₀)) s * ∏ w, ParameterLFactorInv (θ (.inr w)) s) =
      ∏' v : SymplecticTransfer.Pf K.K {v₀}, (ParameterLFactorInv (θ (.inl v.1)) s)⁻¹ := by
  classical
  obtain ⟨S, ⟨x₀, hx⟩, u, h0, h1⟩ := (hL.and ((ev_out D.2.1).and (ev_big v₀))).exists
  have hc : ∀ v, Sum.inl v ∉ S → ∀ k : ℕ, ‖tr θ v k‖ ≤ (N : ℝ) * (qv v : ℝ) ^ (k * B) := fun v hv k => by
    have := tr_bound lf (u v hv) (D.2.2 _) k
    rwa [D.1] at this
  have hd : Differentiable ℂ fun s => f s * ∏ v ∈ S, ParameterLFactorInv (θ v) s :=
    hf.mul (Differentiable.fun_finsetProd fun v _ => ((lf.laws K v).diff_L _).1)
  have hU : ∀ x : ℝ, IsOpen {w : ℂ | x < w.re} := fun x => isOpen_lt continuous_const continuous_re
  have e : f s * ∏ v ∈ S, ParameterLFactorInv (θ v) s = cexp (∑' x, term (tr θ) S s x) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := {w : ℂ | 1 + B < w.re})
      (f := fun s => f s * ∏ v ∈ S, ParameterLFactorInv (θ v) s) (g := fun s => cexp (∑' x, term (tr θ) S s x))
      (z₀ := ((max x₀ (1 + B) + 1 : ℝ) : ℂ)) (fun z _ => hd.analyticAt z)
      (fun z hz => (eul_diff hc hz).2.cexp') (convex_halfSpace_re_gt _).isPreconnected ?_ ?_ hs
    · show 1 + B < _
      rw [ofReal_re]; linarith [le_max_right x₀ (1 + B)]
    · filter_upwards [(hU x₀).mem_nhds (show x₀ < _ by
        rw [ofReal_re]; linarith [le_max_left x₀ (1 + B)])] with z hz
      obtain ⟨_, ⟨y, a, rfl⟩, b⟩ := hx z hz
      rw [b, a.tsum_eq]; simp
  have hb : ∀ v, ∀ a ∈ θ v, |a.2| < s.re := fun v a ha => by linarith [D.2.2 v a ha]
  have p1 := eul_prod lf sh u hb (eul_diff hc hs).1.hasSum
  set F : TotallyRealFieldFinitePlace K → ℂ := fun v => (ParameterLFactorInv (θ (.inl v)) s)⁻¹
  set T := S.toLeft.erase v₀
  have p2 : HasProd (Set.mulIndicator {v | Sum.inl v ∉ S} F) _ := hasProd_subtype_iff_mulIndicator.1 p1
  have p3 : HasProd (Set.mulIndicator (T : Set (TotallyRealFieldFinitePlace K)) F) _ :=
    hasProd_subtype_iff_mulIndicator.1 (T.hasProd F)
  have p4 : HasProd (Set.mulIndicator {v | v ∉ ({v₀} : Finset (TotallyRealFieldFinitePlace K))} F)
      (cexp (∑' x, term (tr θ) S s x) * ∏ v ∈ T, F v) := by
    convert p2.mul p3 using 1
    ext v
    by_cases a : v = v₀
    · subst a; simp [T, h0]
    · by_cases b : Sum.inl v ∈ S <;> simp [T, a, b]
  have p5 := (hasProd_subtype_iff_mulIndicator.2 p4).tprod_eq
  refine Eq.trans ?_ p5.symm
  rw [← e, prod_split v₀ h0 h1, Finset.prod_inv_distrib]
  have : ∏ v ∈ T, ParameterLFactorInv (θ (.inl v)) s ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun v _ => parameterLFactorInv_ne_zero sh v _ (hb _)
  rw [mul_assoc (f s), mul_inv_cancel_right₀ this]

theorem eps_prod (lf : LocalFacts W) (v₀ : TotallyRealFieldFinitePlace K) {θ : W.Fam K} {e : ℂ → ℂ} (h : IsEps θ e) (s : ℂ) :
    e s = (parameterEpsilon (θ (.inl v₀)) s * ∏ w, parameterEpsilon (θ (.inr w)) s) *
      ∏ᶠ v : SymplecticTransfer.Pf K.K {v₀}, parameterEpsilon (θ (.inl v.1)) s := by
  classical
  obtain ⟨S, hS⟩ := eventually_atTop.1 (h.and (ev_big v₀))
  obtain ⟨a, h0, h1⟩ := hS S le_rfl
  have one : ∀ v ∉ S, parameterEpsilon (θ v) s = 1 := fun v hv => by
    have b := (hS (insert v S) (Finset.subset_insert _ _)).1 s
    rw [Finset.prod_insert hv, a s] at b
    exact (mul_eq_right₀ (Finset.prod_ne_zero_iff.2 fun v _ => ((lf.laws K v).diff_eps _).2 s)).1 b.symm
  rw [a s, prod_split v₀ h0 h1]
  congr 1
  rw [finprod_subtype_eq_finprod_cond (p := fun v => v ∉ ({v₀} : Finset (TotallyRealFieldFinitePlace K)))
    (f := fun v => parameterEpsilon (θ (.inl v)) s)]
  refine (finprod_cond_eq_prod_of_cond_iff _ fun {v} hv => ?_).symm
  have : Sum.inl v ∈ S := by by_contra c; exact hv (one _ c)
  simp [this]
end AutomorphicComparison
end
end
section
open NumberField IsDedekindDomain Filter Complex Topology
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {R : LLC W} {K : TotallyRealSubfield} {n : ℕ} {lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : TotallyRealFieldFinitePlace K}

theorem datum_tensor (lf : LocalFacts W) (af : AutFacts W) {b : ℝ} {φ : W.Fam K} (D : Datum n b φ)
    (τ : W.Cusp K) : Datum (W.rank τ * n) (b + 1 / 2) (tensorFamily₂ (W.par τ) φ) := by
  refine ⟨fun v => by rw [tensorFamily₂, (lf.laws K v).dim_tensorParameter, af.par_dim, D.1],
    ((af.par_unr τ).and D.2.1).mono fun v h => (lf.laws _ _).unramified_tensorParameter h.1 h.2, fun v x hx => ?_⟩
  obtain ⟨a, ha, c, hc, -, e⟩ := mem_tensorParameter.1 hx
  have := (af.exp τ v).1 a ha
  rw [e]; linarith [abs_add_le a.2 c.2, D.2.2 v c hc]
theorem datum_dual (lf : LocalFacts W) {b : ℝ} {φ : W.Fam K} (D : Datum n b φ) :
    Datum n b (dualFamily₂ φ) := by
  refine ⟨fun v => by rw [dualFamily₂, (lf.laws K v).parameterDim_dualParameter, D.1], eventually_unramified_dualFamily lf D.2.1, fun v x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  simpa using D.2.2 v c hc

theorem loc_fac (G : Glob R K n lam v₀) {σ 𝒲} (h1 : SymplecticTransfer.InT G.ψ G.m G.σ0 σ) (h2 : SymplecticTransfer.IsComp G.ψ G.m σ 𝒲)
    (v : SymplecticTransfer.Pf K.K {v₀}) {φ} {𝔣 : SymplecticTransfer.Fam n v.1} {z} (h : RealAt R φ 𝔣 z) (s : ℂ) :
    SymplecticTransfer.iL G.ℒ (𝒲 v) 𝔣 (fun i => s + z i) = ParameterLFactorInv (tenP (W.par (G.tau σ) (.inl v.1)) φ) s ∧
    SymplecticTransfer.iLd G.ℒ (𝒲 v) 𝔣 (fun i => s - z i) = ParameterLFactorInv (tenP (W.par (G.tau σ) (.inl v.1)) (dualP φ)) s ∧
    SymplecticTransfer.eps G.ℒ (𝒲 v) 𝔣 (fun i => s + z i) = parameterEpsilon (tenP (W.par (G.tau σ) (.inl v.1)) φ) s := by
  obtain ⟨a, x, ha, hx, rfl⟩ := h
  have e : ∀ i, ({(a i, x i)} : (W.loc K (.inl v.1)).Par) = shift (x i) {(a i, 0)} := fun i => by
    simp [shift]
  simp only [e, dualParameter_sum, dualParameter_shift, tensorParameter_sum, tensorParameter_shift, parameterLFactorInv_sum₂, parameterEpsilon_sum, parameterLFactorInv_shift,
    parameterEpsilon_shift, SymplecticTransfer.iL, SymplecticTransfer.iLd, SymplecticTransfer.eps, hx, ← ha, ofReal_neg, ← sub_eq_add_neg]
  exact ⟨Finset.prod_congr rfl fun i _ => (G.Lε σ 𝒲 h1 h2 v _ i _ _).1,
    Finset.prod_congr rfl fun i _ => (G.Lε σ 𝒲 h1 h2 v _ i _ _).2.1,
    Finset.prod_congr rfl fun i _ => (G.Lε σ 𝒲 h1 h2 v _ i _ _).2.2⟩

theorem inv_ne {L : LocalFactorsTheory.LocalLFactorData} {x : ℝ} (h : L.Reg x) {s : ℂ} (hs : x ≤ s.re) : L.inv s ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [h.1 j])))
    (Finset.prod_ne_zero_iff.2 fun j _ e => ?_)
  obtain ⟨q1, q2⟩ := h.2 j
  have q0 : 0 < L.q j := by linarith
  have := congrArg norm (sub_eq_zero.1 e)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos q0, neg_re, Real.rpow_neg q0.le, norm_one,
    eq_mul_inv_iff_mul_eq₀ (by positivity), one_mul] at this
  linarith [Real.rpow_le_rpow_of_exponent_le q1.le hs]

theorem stNice : StNice := by
  intro W R K n lam v₀ G b φ Φ lf af l11 sh hp hv hs D ⟨r1, r2⟩ hN σ 𝒲 h1 h2
  have hτ := (G.T_eq _).2 ⟨σ, h1, rfl⟩
  obtain ⟨f, g, e, a1, a2, a3, a4, a5, a6, a7⟩ := hN _ hτ
  have sd : ∀ v, dualP (W.par (G.tau σ) v) = W.par (G.tau σ) v := fun v => by
    have := congrFun (af.par_dual (G.tau σ)) v
    rw [(l11 K n lam v₀ hp hv hs _ hτ).2.1] at this
    exact this.symm
  have DT := datum_tensor lf af D (G.tau σ)
  refine ⟨f, g, a1, a7, fun s => ⟨fun h => ⟨?_, ?_⟩, ?_⟩⟩
  · rw [eq_inv_mul_iff_mul_eq₀ (inv_ne Φ.reg.1 (by linarith)), (r2 _ hτ s).1, mul_comm,
      euler lf sh v₀ DT a1 a3 (by linarith)]
    exact tprod_congr fun v => by rw [(loc_fac G h1 h2 v (r1 v) s).1]; rfl
  · rw [eq_inv_mul_iff_mul_eq₀ (inv_ne Φ.reg.2.1 (by linarith)), (r2 _ hτ s).2.1, mul_comm,
      euler lf sh v₀ (datum_dual lf DT) a2 a4 (by linarith)]
    refine tprod_congr fun v => ?_
    rw [(loc_fac G h1 h2 v (r1 v) s).2.1, dualFamily₂, tensorFamily₂, (lf.laws _ _).dual_tensorParameter, sd]
  · rw [a6, eps_prod lf v₀ a5 s, (r2 _ hτ s).2.2]
    congr 2
    exact finprod_congr fun v => (loc_fac G h1 h2 v (r1 v) s).2.2.symm

theorem stNonVan : StNonVan := by
  intro W R K n lam v₀ G b φ Φ s₀ lf af sh D ⟨r1, _⟩ ⟨σ, 𝒲, E, h1, h2, ⟨e1, e2⟩, e3⟩
  refine ⟨_, (G.T_eq _).2 ⟨σ, h1, rfl⟩, fun f hf hL => ?_⟩
  have DT := datum_tensor lf af D (G.tau σ)
  have hd : Differentiable ℂ fun s => f s * (ParameterLFactorInv (tensorFamily₂ (W.par (G.tau σ)) φ (.inl v₀)) s *
      ∏ w, ParameterLFactorInv (tensorFamily₂ (W.par (G.tau σ)) φ (.inr w)) s) :=
    hf.mul (((lf.laws K _).diff_L _).1.mul
      (Differentiable.fun_finsetProd fun v _ => ((lf.laws K _).diff_L _).1))
  have := ext_half hd e1 (b + 2) (.of_all fun s hs => by
    rw [euler lf sh v₀ DT hf hL (by linarith), e2 s hs.le]
    exact tprod_congr fun v => by rw [(loc_fac G h1 h2 v (r1 v) s).1]; rfl) (1 / 2 + s₀)
  exact this ▸ e3
end AutomorphicComparison
end
end
