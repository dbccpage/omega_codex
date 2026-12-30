import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.FibreSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.CycleClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical ArtinAllFields.Kron.EulerLocalisation
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open ArtinAllFields.Ch ArtinAllFields.Cx

theorem fib_pow {p g₀ : ℕ} [Fact p.Prime] {R Δ I Q W₀ : Type} [CommRing R] [CommGroup Δ] [MulAction Δ I]
    [AddCommGroup Q] [TopologicalSpace Q] [NonarchimedeanAddGroup Q] [T2Space Q] [LocallyCompactSpace Q]
    [AddCommGroup W₀] [Module R W₀]
    (free : ∀ (γ : Δ) (i : I), γ • i = i → γ = 1)
    (tf : ∀ γ : Δ, IsOfFinOrder γ → γ = 1)
    (rk : ∀ s : Finset Δ, ∃ e : Fin g₀ → Δ, Subgroup.closure (s : Set Δ) = Subgroup.closure (Set.range e))
    {τ : Δ → Q} (mul : ∀ γ γ' : Δ, τ (γ * γ') = τ γ + τ γ') (de : DenseRange τ)
    {Λ : AddSubgroup Q} (cpt : IsCompact (Λ : Set Q)) (hp : ∀ w : W₀, p • w = 0)
    (D : Q ≃ₜ+ Q) (hΛ : Λ.map (D : Q →+ Q) = Λ) (b : Q) (π : I ≃ I) (q : Δ ≃* Δ)
    (hπ : ∀ (γ : Δ) (i : I), π (γ • i) = q γ • π i) (hq : ∀ γ, τ (q γ) = D (τ γ)) :
    KillsBy (fib R I Λ τ W₀) (((fib R I Λ τ W₀).map (fib R I Λ τ W₀) π fun φ x => φ (D.symm (x - b))) ^
      (p ^ nodupWordCount g₀).factorial) 1 1 := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · have h0 (x : (fib R I Λ τ W₀).Ch) : x = 0 := by
      induction x using Sys.Ch.ind' with
      | zero => rfl
      | of s ne a m => exact (ne (List.eq_nil_iff_forall_not_mem.2 fun i => (hI.false i).elim)).elim
      | add x y a b => rw [a, b, add_zero]
    exact fun z _ => ⟨0, (h0 _).trans (h0 _).symm⟩
  set Φ := fib R I Λ τ W₀
  set fQ : (Q → W₀) → Q → W₀ := fun φ x => φ (D.symm (x - b))
  set N := (p ^ nodupWordCount g₀).factorial
  have v : Φ.Valid := FibreCubesAndLattices.valid free mul
  intro z hz
  have Dl {l : Q} (hl : l ∈ Λ) : D.symm l ∈ Λ := by
    rw [← hΛ] at hl; obtain ⟨l', h', rfl⟩ := hl; simpa using h'
  have m : Φ.IsMap Φ q π fQ :=
    ⟨hπ, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ a _ => funext fun x => by
        show a (D.symm (x - b) - τ γ) = a (D.symm (x - τ (q γ) - b))
        rw [hq, sub_right_comm x, map_sub D.symm (x - b)]; simp,
      fun _ _ a (k : a ∈ fibSub R Λ W₀) => show fQ a ∈ fibSub R Λ W₀ from
        ⟨⟨k.1.1.comp_continuous (D.symm.continuous.comp (continuous_sub_right b)),
          k.1.2.comp_homeomorph ((Homeomorph.subRight b).trans D.symm.toHomeomorph), Set.subset_univ _⟩,
          fun l hl x => by
            show a (D.symm (x + l - b)) = a (D.symm (x - b))
            rw [add_sub_right_comm, map_add]; exact k.2 _ (Dl hl) _⟩,
      fun _ _ a _ k => by
        obtain rfl := (Submodule.mem_bot R).1 (show a ∈ (⊥ : Submodule R (Q → W₀)) from k)
        exact (Submodule.mem_bot R).2 rfl⟩
  set A := Φ.map Φ π fQ
  have hA : ∀ x, d (A x) = A (d x) := (m.isHom v v).comm
  let K := LinearMap.range Φ.D
  have leK : K ≤ K.comap A := by
    rintro _ ⟨y, rfl⟩; exact ⟨A y, hA y⟩
  let A' : Module.End R (Φ.Ch ⧸ K) := K.mapQ K A leK
  have A'pow (n : ℕ) (x : Φ.Ch) : K.mkQ ((A ^ n) x) = (A' ^ n) (K.mkQ x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]; rfl
  let V := FibreCubesAndLattices.AllLatticeClasses R W₀ Λ τ i
  let post : (W₀ →ₗ[R] Φ.Ch ⧸ K) →+ (W₀ →ₗ[R] Φ.Ch ⧸ K) :=
    .mk' (fun φ => A' ∘ₗ φ) fun φ ψ => LinearMap.comp_add φ ψ A'
  let mv (U : FibreCubesAndLattices.CompactOpenOverlattice Λ) : FibreCubesAndLattices.CompactOpenOverlattice Λ := ⟨U.1.map (D : Q →+ Q), D.toHomeomorph.isOpenMap _ U.2.1,
    U.2.2.1.image D.continuous, hΛ.ge.trans (AddSubgroup.map_mono U.2.2.2)⟩
  let um (U : FibreCubesAndLattices.CompactOpenOverlattice Λ) : FibreCubesAndLattices.CompactOpenOverlattice Λ := ⟨U.1.comap (D : Q →+ Q), U.2.1.preimage D.continuous,
    D.toHomeomorph.isCompact_preimage.2 U.2.2.1, fun l hl => U.2.2.2 (hΛ.le (AddSubgroup.mem_map_of_mem _ hl))⟩
  have mv_um (U : FibreCubesAndLattices.CompactOpenOverlattice Λ) : mv (um U) = U := Subtype.ext (AddSubgroup.map_comap_eq_self_of_surjective D.surjective U.1)
  let q' : Additive Δ → Additive Δ := fun t => Additive.ofMul (q t.toMul)
  have post_om (U : FibreCubesAndLattices.CompactOpenOverlattice Λ) (ts : List (Additive Δ)) (ht : ∀ t ∈ ts, τ t.toMul ∈ U.1) :
      post (FibreCubesAndLattices.om R W₀ Λ τ i U ts) = FibreCubesAndLattices.om R W₀ Λ τ i (mv U) (ts.map q') := by
    have ht' : ∀ t ∈ ts.map q', FibreCubesAndLattices.tau mul t ∈ (mv U).1 := by
      simp only [List.mem_map]; rintro _ ⟨t, mt, rfl⟩
      exact ⟨τ t.toMul, ht t mt, (hq _).symm⟩
    have e : (fun s => post (FibreCubesAndLattices.cls K.mkQ U 0 s)) = ArtinAllFields.Kron.EulerLocalisation.pull π (FibreCubesAndLattices.cls K.mkQ (mv U) (b : Q ⧸ (mv U).1)) := by
      refine funext fun s => LinearMap.ext fun w => ?_
      rw [ArtinAllFields.Kron.EulerLocalisation.pull_apply, FibreCubesAndLattices.cls_apply]
      show K.mapQ K A leK (K.mkQ (Φ.of s (FibreCubesAndLattices.bx (R := R) U 0 w).1)) = _
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, ← Submodule.mkQ_apply, m.map_of (FibreCubesAndLattices.bx (R := R) U 0 w).2]
      refine congrArg K.mkQ (congrArg _ (funext fun x => ?_))
      simp only [fQ, FibreCubesAndLattices.overlatticeCosetFunction_apply]
      refine if_congr ?_ rfl rfl
      rw [QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq]
      show _ ↔ -x + b ∈ U.1.map (D : Q →+ Q)
      rw [show -x + b = -(x - b) by abel]
      refine ⟨fun h => ⟨_, neg_mem h, ?_⟩, fun ⟨u, hu, e⟩ => ?_⟩
      · show D (-D.symm (x - b)) = _; simp
      · have e' : D u = -(x - b) := e
        rw [show x - b = D (-u) by rw [map_neg, e', neg_neg]]
        simpa using neg_mem hu
    rw [FibreCubesAndLattices.om, FibreCubesAndLattices.om, FibreCubesAndLattices.map_ω, e, FibreCubesAndLattices.ω_pull (g := π) (q := q') (fun t v => hπ t.toMul v),
      FibreCubesAndLattices.ω_cls free mul K.mkQ FibreCubesAndLattices.mkQ_d de (mv U) _ (π i) i ht']
  have mapsTo : Set.MapsTo post V V := fun φ ⟨U, hU⟩ => ⟨mv U, by
    refine (AddSubgroup.closure_le ((FibreCubesAndLattices.EdgeGeneratedClassGroup R W₀ i (mv U) {t | τ t.toMul ∈ (mv U).1}).comap post)).2 ?_ hU
    rintro _ ⟨ts, ht, rfl⟩
    refine AddSubgroup.subset_closure ⟨ts.map q', ?_, (post_om U ts ht).symm⟩
    simp only [List.mem_map]; rintro _ ⟨t, mt, rfl⟩
    exact ⟨τ t.toMul, ht t mt, (hq _).symm⟩⟩
  have surjOn : Set.SurjOn post V V := fun φ ⟨U, hU⟩ => by
    have le : FibreCubesAndLattices.EdgeGeneratedClassGroup R W₀ i U {t | τ t.toMul ∈ U.1} ≤
        (FibreCubesAndLattices.EdgeGeneratedClassGroup R W₀ i (um U) {t | τ t.toMul ∈ (um U).1}).map post := (AddSubgroup.closure_le _).2 (by
      rintro _ ⟨ts, ht, rfl⟩
      let q'' : Additive Δ → Additive Δ := fun t => Additive.ofMul (q.symm t.toMul)
      have ht' : ∀ t ∈ ts.map q'', τ t.toMul ∈ (um U).1 := by
        simp only [List.mem_map]; rintro _ ⟨t, mt, rfl⟩
        show D (τ (q.symm t.toMul)) ∈ U.1
        rw [← hq, MulEquiv.apply_symm_apply]; exact ht t mt
      refine ⟨_, AddSubgroup.subset_closure ⟨ts.map q'', ht', rfl⟩, (post_om _ _ ht').trans ?_⟩
      rw [mv_um, List.map_map]
      congr 1
      exact List.map_id'' (fun t => by simp [q', q'']) ts)
    obtain ⟨ψ, h1, h2⟩ := le hU
    exact ⟨ψ, ⟨um U, h1⟩, h2⟩
  have bound (F : Finset (W₀ →ₗ[R] Φ.Ch ⧸ K)) (hF : ↑F ⊆ V) : F.card ≤ p ^ nodupWordCount g₀ :=
    FibreCubesAndLattices.card_latticeClasses_le free mul de tf rk hp cpt i F hF
  have fin : V.Finite := by
    by_contra h
    obtain ⟨F, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (p ^ nodupWordCount g₀ + 1)
    exact absurd (bound F h1) (by omega)
  have := fin.fintype
  let σ : Equiv.Perm V := Equiv.ofBijective (mapsTo.restrict post V V)
    (Finite.surjective_iff_bijective.1 (Set.MapsTo.restrict_surjective_iff mapsTo |>.2 surjOn))
  have hN : σ ^ N = 1 := by
    refine orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_card.trans ?_)
    rw [Fintype.card_perm]
    exact Nat.factorial_dvd_factorial ((Set.toFinset_card V).symm.le.trans (bound V.toFinset (by simp)))
  have σpow (n : ℕ) (φ : V) : ((σ ^ n) φ).1 = (A' ^ n) ∘ₗ φ.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ']
      show post ((σ ^ n) φ).1 = _
      rw [ih]; rfl
  let S : Submodule R (Φ.Ch ⧸ K) := ⨆ φ ∈ V, LinearMap.range φ
  have hS : ∀ x ∈ S, (A' ^ N) x = x := fun x mx => by
    have : S ≤ LinearMap.ker (A' ^ N - LinearMap.id) := iSup₂_le fun φ mφ => by
      rintro _ ⟨w, rfl⟩
      have := LinearMap.congr_fun (σpow N ⟨φ, mφ⟩) w
      rw [hN] at this
      simpa [LinearMap.mem_ker, sub_eq_zero] using this.symm
    simpa [LinearMap.mem_ker, sub_eq_zero] using this mx
  have inS : K.mkQ z ∈ S := by
    refine (Submodule.Quotient.mk_eq_zero S).1 (FibreCubesAndLattices.cycle_zero free mul de tf cpt (S.mkQ ∘ₗ K.mkQ) (fun x => ?_) i (fun U ts ht => ?_) hz)
    · rw [LinearMap.comp_apply, FibreCubesAndLattices.mkQ_d, map_zero]
    · let f : (W₀ →ₗ[R] Φ.Ch ⧸ K) →+ (W₀ →ₗ[R] (Φ.Ch ⧸ K) ⧸ S) :=
        .mk' (fun φ => S.mkQ ∘ₗ φ) fun φ ψ => LinearMap.comp_add φ ψ S.mkQ
      refine (FibreCubesAndLattices.map_ω f i ts (FibreCubesAndLattices.cls K.mkQ U 0)).symm.trans (LinearMap.ext fun w => ?_)
      exact (Submodule.Quotient.mk_eq_zero S).2
        (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem ⟨U, AddSubgroup.subset_closure ⟨ts, ht, rfl⟩⟩ ⟨w, rfl⟩))
  have fixed : K.mkQ ((A ^ N) z - z) = 0 := by rw [map_sub, A'pow, hS _ inS, sub_self]
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero K).1 fixed
  refine ⟨y, ?_⟩
  rw [pow_one]
  rw [LinearMap.sub_apply, one_smul]
  exact hy

end ArtinAllFieldsProofs.StrataBlockAnnihilation
