import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.JointEigenspaces

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Main.Top
open GeneralLinearForms.ClassicalMaassForms (CompletionRealEquiv IsAdelicMaassFunction)
open GeneralLinearForms.ClassicalHecke (HasNebentypusLevel IsLevelFunctionWithCharacter)
open GeneralLinearForms.Newforms (CuspEigenformOfRank Full Level)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open GeneralLinearForms.Proofs₂.RotationFixedEigenforms

variable [AdeleTopologyProperties ℚ] {m N : ℕ} {χ : DirichletCharacter ℂ N} {l : Multiset ℂ} {F : CuspEigenformOfRank ℚ m} {φ : GL (Fin (m + 1)) ℝ → ℂ}

theorem modulus (hN : N ≠ 0) : ∃ M : (Ad ℚ)ˣ, IsModulus₂ Set.univ M ∧ ∀ v, pv v M.val = N :=
  have ⟨⟨M, a, b⟩, _⟩ := s_TwistsAndSmoothing_St_lvN ℚ N hN
  ⟨M, ⟨a, fun v => by rw [b v]; exact ((adelic_analysis_basis_statement ℚ).nrm v _).1.2 (natCast_mem _ N), fun v hv => absurd (Set.mem_univ v) hv⟩, b⟩
theorem space_sub (h9 : CharacterParityCorrespondence) (hm : 0 < m) (hN : N ≠ 0) (χ : DirichletCharacter ℂ N) (hl : l.card = m + 1) : (Submodule.span ℂ (Space m χ l) : Set _) = Space m χ l := by
  obtain ⟨M, hM, hv⟩ := modulus hN
  obtain ⟨e⟩ := nonempty_realPlaceIso (Rat.castHom ℂ)
  obtain ⟨E, hE, -⟩ := classicalMaassForms_spc_holds ℚ (m + 1) M ⊤ hM fun _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  obtain ⟨P, hP, -⟩ := s_ClassicalMaassForms_St_infL _ _ (infinitePlaceEmbedding _ e : GL (Fin (m + 1)) ℝ →* _) l hl
  obtain ⟨Q, hQ, -⟩ := classical_hecke_aux_one m N χ
  have : Space m χ l = (E.map (⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : AdelicBoundedContinuous ℚ (m + 1) →ₗ[ℂ] G ℚ (m + 1) → ℂ) ⊓ (P ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e) ⊓ Q)).map (clL e) := by
    rw [← (h9.1 m hm N hN χ M _ e l hv hl).1.image_eq, Submodule.map_coe]
    refine congrArg _ (Set.ext fun Φ => ⟨fun ⟨a, b⟩ => ?_, ?_⟩)
    · exact ⟨⟨.ofNormedAddCommGroup Φ a.cont _ a.bdd.choose_spec, (hE _).2 ⟨⟨a.cu, a.zi, a.lev⟩, trivial⟩, rfl⟩, ⟨(hP _).2 a.inf, a.rot⟩, (hQ _).2 b⟩
    · rintro ⟨⟨Φ, a, rfl⟩, ⟨b, c⟩, d⟩
      obtain ⟨⟨x, y, z⟩, -⟩ := (hE _).1 a
      exact ⟨⟨Φ.continuous, ⟨_, Φ.norm_coe_le_norm⟩, x, y, z, c, (hP _).1 b⟩, (hQ _).1 d⟩
  rw [this, Submodule.span_eq]
theorem Setup.sub (X : Setup F) (N : ℕ) : ∃ U : Submodule ℂ (G ℚ (m + 1) → ℂ), X.V N = U := by
  obtain ⟨U, -, -, hU⟩ := X.full.choose_spec.space
  exact ⟨⟨⟨⟨X.V N, fun a b => ⟨(hU _).1 (U.add_mem ((hU _).2 a.1) ((hU _).2 b.1)), (RotationFixedSubmodule _).add_mem a.2.1 b.2.1, fun p v e ϖ u κ x y g => by
    rw [Pi.add_apply, a.2.2 p v e ϖ u κ x y, b.2.2 p v e ϖ u κ x y, Pi.add_apply]⟩⟩, .inl rfl, (RotationFixedSubmodule _).zero_mem, fun _ _ _ _ _ _ _ _ _ => rfl⟩,
    fun c _ a => ⟨(hU _).1 (U.smul_mem c ((hU _).2 a.1)), (RotationFixedSubmodule _).smul_mem c a.2.1, fun p v e ϖ u κ x y g => by rw [Pi.smul_apply, a.2.2 p v e ϖ u κ x y, Pi.smul_apply]⟩⟩, rfl⟩

variable (m χ l) in
def Atoms (β : ℕ → Multiset ℂ) : Set (GL (Fin (m + 1)) ℝ → ℂ) := {φ | ∃ (F : CuspEigenformOfRank ℚ m) (X : Setup F), X.Spherical ∧ X.l = l ∧ l.sum = 0 ∧ (∀ τ, HasInfinitesimalCharacter τ F.φ l) ∧ X.β = β ∧
  X.f ∣ N ∧ HasDeterminantCharacter χ β ∧ φ ∈ cl X.er '' X.V N}

variable (h6 : St_one) (h8 : St_sa) (h9 : CharacterParityCorrespondence) (h10 : St_hecke) (hm : 0 < m) (hN : N ≠ 0)
include h9 hm hN
theorem adelic (X : Setup F) (s : X.Spherical) (z : X.l.sum = 0) (d : X.f ∣ N) (c : HasDeterminantCharacter χ X.β) : Set.InjOn (cl X.er) (X.V N) ∧ Set.MapsTo (cl X.er) (X.V N) (Space m χ X.l) := by
  obtain ⟨M, -, hv⟩ := modulus hN
  have b := (h9.1 m hm N hN χ M _ X.er _ hv X.card).1
  have : X.V N ⊆ {Φ | IsAdelicMaassFunction (infinitePlaceEmbedding _ X.er) M X.l Φ ∧ HasNebentypusLevel χ Φ} := fun Φ a => have x := (h9.2 m F X hm s z N hN d).2.2 Φ a
    ⟨x.1 M hv, (eq_or_ne Φ 0).elim (fun y => y ▸ fun _ _ _ _ => mul_zero _) fun y => (x.2.1 y χ).2 c⟩
  exact ⟨b.injOn.mono this, b.mapsTo.mono_left this⟩
include h10
theorem cl_mem (X : Setup F) (s : X.Spherical) (z : X.l.sum = 0) (d : X.f ∣ N) (c : HasDeterminantCharacter χ X.β) : cl X.er '' X.V N ⊆ HeckeEigenpart m χ X.l X.β := by
  rintro _ ⟨Φ, a, rfl⟩
  exact ⟨(adelic h9 hm hN X s z d c).2 a, (eventually_gt_atTop N).mono fun p b hp => (h10 m F X hm s z N hN d χ c Φ a p hp fun x =>
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (x.trans (Nat.div_dvd_of_dvd d))).not_gt b).1⟩
theorem atoms_sub (β) : Atoms m χ l β ⊆ HeckeEigenpart m χ l β := by
  rintro φ ⟨F, X, s, rfl, z, -, rfl, d, c, a⟩
  exact cl_mem h9 h10 hm hN X s z d c a
omit h10
include h6 h8
theorem mem_atoms (h : φ ∈ Space m χ l) : φ ∈ Submodule.span ℂ {ψ | ∃ β, ψ ∈ Atoms m χ l β} := by
  rcases h with rfl | h
  · exact zero_mem _
  obtain ⟨e⟩ := nonempty_realPlaceIso (Rat.castHom ℂ)
  have c := h.2.1.2.2.1
  have z := s_ClassicalMaassForms_St_tr0 _ φ l h.2.1.2.2.2 c.ne fun g o t _ x => c.hn g o (t * t) (by simp [x, smul_smul])
  obtain ⟨M, Φ, hM, hv, a, b, r⟩ := s_ClassicalHecke_St_ad1 m N χ l φ _ e h
  obtain ⟨s, Φ, rfl, sp, hs⟩ := s_ClassicalHecke_St_eg1 m N χ _ e M l Φ hM hv z a b
  rw [← symmetrization_eq_of_eqOn_det_pos c r]
  refine Submodule.span_induction (p := fun (ψ : AdelicBoundedContinuous ℚ (m + 1)) _ => clL e ψ ∈ Submodule.span ℂ {ψ | ∃ β, ψ ∈ Atoms m χ l β}) (fun ψ x => Submodule.subset_span ?_)
    ((clL e).map_zero ▸ zero_mem _) (fun x y _ _ u v => (clL e).map_add x y ▸ add_mem u v) (fun t x _ u => (clL e).map_smul t x ▸ Submodule.smul_mem _ t u) sp
  obtain ⟨cu, lev, pc, rot, inf, sat⟩ := hs ψ x
  obtain ⟨X⟩ := setup ⟨ψ, cu, (unit_ae hN hv).mono sat⟩
  rw [X.j_eq] at rot inf
  have v : ⇑ψ ∈ X.V N := ⟨.inr ⟨cu, same_refl _, M, hM, lev⟩, rot, (h8 m hm N χ M _ e ψ ⟨hN, hv, ((adelicAnalysis_cusp_holds ℚ _ _).1 cu).1, lev, pc⟩).1⟩
  have sp : X.Spherical := ⟨ψ, cu.ne, v.1, rot⟩
  obtain rfl := X.inf_eq (same_refl _) (τ := X.τ) (X.inf_iff.2 inf)
  obtain ⟨p, hp⟩ := (h6.2 m _ X hm).1 sp
  have d := ((((h6.2 m _ X hm).2 p hp).2 sp N hN).2 ψ v).1 cu.ne
  exact ⟨_, _, X, sp, rfl, z, fun _ => X.inf_iff.2 inf, rfl, d, (((h9.2 m _ X hm sp z N hN d).2.2 ψ v).2.1 cu.ne χ).1 pc, ψ, v, by rw [cl, ← X.j_eq e]; rfl⟩
include h10
theorem part_sub (X : Setup F) (h : φ ∈ HeckeEigenpart m χ l X.β) : φ = 0 ∨ (X.f ∣ N ∧ HasDeterminantCharacter χ X.β) ∧ φ ∈ cl X.er '' X.V N := by
  have s := pick (fun β _ a => (atoms_sub h9 h10 hm hN β a).2) h.2 (mem_atoms h6 h8 h9 hm hN h.1)
  have k (ψ) : ψ ∈ {ψ | ∃ b, Sim X.β b ∧ ψ ∈ Atoms m χ l b} → (X.f ∣ N ∧ HasDeterminantCharacter χ X.β) ∧ ψ ∈ cl X.er '' X.V N := by
    rintro ⟨_, u, F', X', -, -, -, -, rfl, d, c, Ψ, v, rfl⟩
    have r {F : CuspEigenformOfRank ℚ m} (X : Setup F) (p : Nat.Primes) : 0 ∉ X.β p := X.beta_eq_at_placeOfPrime p ▸ (full_roots X.full.choose_spec _).1
    have e := X.same X' (u.mono fun p x hp => eq_of_hZ_eq (r X ⟨p, hp⟩) (r X' ⟨p, hp⟩) (x hp))
    obtain ⟨-, -, f, b⟩ := X.data_eq X' e
    exact ⟨⟨f ▸ d, b ▸ c⟩, Ψ, ⟨V_congr e ▸ v.1, X.j_eq X'.er ▸ v.2.1, v.2.2⟩, by rw [cl, cl, X.j_eq X'.er]⟩
  by_cases c : X.f ∣ N ∧ HasDeterminantCharacter χ X.β
  · obtain ⟨U, hU⟩ := X.sub N
    rw [hU] at k ⊢
    exact .inr ⟨c, (Submodule.span_le (p := U.map (clL X.er))).2 (fun ψ a => (k ψ a).2) s⟩
  · exact .inl ((Submodule.span_le (p := ⊥)).2 (fun ψ a => (c (k ψ a).1).elim) s)
omit hN
theorem system (X : Setup F) (s : X.Spherical) (z : X.l.sum = 0) {x : Data} (f : X.f = x.f) (b : X.β = x.β) (p : Parity (m + 1) X.L x.e) : IsSystem m X.l x := by
  refine ⟨fun p hp => ?_, b ▸ (h9.2 m F X hm s z _ x.pos.ne' f.dvd).1, fun N hN χ => ?_, fun N hN χ φ a => ?_⟩ <;> rw [← f, ← b] at *
  · rw [show X.β p = _ from X.beta_eq_at_placeOfPrime ⟨p, hp⟩, hp.dvd_iff_one_le_factorization X.names.1.ne', not_le, Nat.lt_one_iff, show X.f.factorization p = _ from X.fac ⟨p, hp⟩]
    exact full_roots X.full.choose_spec _
  · split_ifs with c
    · obtain ⟨U, hU⟩ := X.sub N
      have i := (adelic h9 hm hN X s z c.1 c.2).1
      rw [← ((((h6.2 m _ X hm).2 _ p).2 s N hN).1 c.1), (cl_mem h9 h10 hm hN X s z c.1 c.2).antisymm' fun φ a => (part_sub h6 h8 h9 h10 hm hN X a).elim
        (fun y => ⟨0, hU ▸ U.zero_mem, (clL _).map_zero.trans y.symm⟩) And.right]
      rw [hU] at i ⊢
      rw [Set.finrank, Set.finrank, show cl X.er '' SetLike.coe U = SetLike.coe (U.map (clL X.er)) from rfl, Submodule.span_eq, Submodule.span_eq, ← LinearMap.range_domRestrict]
      exact LinearMap.finrank_range_of_inj fun u v y => Subtype.ext (i u.2 v.2 y)
    · rw [Set.finrank, Submodule.span_eq_bot.2 fun φ a => (part_sub h6 h8 h9 h10 hm hN X a).resolve_right fun y => c y.1, finrank_bot]
  · rcases part_sub h6 h8 h9 h10 hm hN X a with rfl | ⟨c, Φ, v, rfl⟩
    · exact ⟨by simp, fun p _ _ => ⟨roots_iff.2 (by simp), funext fun _ => by simp [Tm]⟩⟩
    · exact ⟨fun g => ((h9.2 m F X hm s z N hN c.1).2.2 Φ v).2.2 _ g p, h10 m F X hm s z N hN c.1 χ c.2 Φ v⟩
omit h8 h9 h10 in
theorem Setup.data (X : Setup F) (s : X.Spherical) : ∃ x : Data, X.f = x.f ∧ X.β = x.β ∧ Parity (m + 1) X.L x.e :=
  have ⟨e, he⟩ := (h6.2 m _ X hm).1 s
  ⟨⟨X.f, e, X.β, X.names.1, by have := he 0 m.succ_pos; omega, X.names.2.1⟩, rfl, rfl, he⟩

omit [AdeleTopologyProperties ℚ] hm in
theorem s_sum : St_sum := by
  refine ⟨fun m hm N hN χ l => ?_, fun m hm l x => ⟨fun h => ?_, fun F X ⟨s, a, z, f, b, p⟩ => a ▸ system h6 h8 h9 h10 hm X s (a ▸ z) f b p⟩⟩
  · have := s_Ra_adelesLocallyCompact ℚ
    obtain ⟨u, _⟩ : (Submodule.span ℂ (Space m χ l) : Set _) = Space m χ l ∧ FiniteDimensional ℂ (Submodule.span ℂ (Space m χ l)) := by
      by_cases hl : l.card = m + 1
      · obtain ⟨M, -, hv⟩ := modulus hN
        exact ⟨space_sub h9 hm hN χ hl, (nonempty_realPlaceIso (Rat.castHom ℂ)).elim fun e => (h9.1 m hm N hN χ M _ e l hv hl).2⟩
      · rw [show Space m χ l = (⊥ : Submodule ℂ (GL (Fin (m + 1)) ℝ → ℂ)) from Set.ext fun φ => or_iff_left fun y => hl y.2.1.2.2.2.1, Submodule.span_eq]
        exact ⟨rfl, inferInstance⟩
    have le (T : Finset Data) : Submodule.span ℂ (⋃ x ∈ T, HeckeEigenpart m χ l x.β) ≤ Submodule.span ℂ (Space m χ l) := Submodule.span_mono (Set.iUnion₂_subset fun _ _ _ => And.left)
    have fin : {x | IsSystem m l x ∧ x.f ∣ N ∧ HasDeterminantCharacter χ x.β}.Finite := by_contra fun y => by
      obtain ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq y (Module.finrank ℂ (Submodule.span ℂ (Space m χ l)) + 1)
      have := (rank_sum hN T a).symm.trans_le (Submodule.finrank_mono (le T))
      have := T.card_nsmul_le_sum (fun x => dn (m + 1) (N / x.f)) 1 fun x c => dn_pos m (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (a c).2.1) x.pos).ne'
      rw [smul_eq_mul] at this
      omega
    have e := (le fin.toFinset).antisymm' (Submodule.span_le.2 fun φ a => Submodule.span_mono (by
      rintro ψ ⟨β, y⟩
      obtain ⟨F, X, s, rfl, z, -, rfl, d, c, -⟩ := id y
      obtain ⟨x, f, b, p⟩ := X.data h6 hm s
      exact Set.mem_iUnion₂.2 ⟨x, fin.mem_toFinset.2 ⟨system h6 h8 h9 h10 hm X s z f b p, f ▸ d, b ▸ c⟩, b ▸ atoms_sub h9 h10 hm hN _ y⟩) (mem_atoms h6 h8 h9 hm hN a))
    exact ⟨_, fin.toFinset, u, ‹_›, fun _ => fin.mem_toFinset, e, by rw [e]; exact rank_sum hN _ fun _ => fin.mem_toFinset.1⟩
  · obtain ⟨χ, -, φ, a, y⟩ := h.form
    refine by_contra fun n => y.2.1.2.2.1.ne ((Submodule.span_le (p := ⊥)).2 ?_
      (pick (fun β _ a => (atoms_sub h9 h10 hm x.pos.ne' β a).2) a.2 (mem_atoms h6 h8 h9 hm x.pos.ne' a.1)))
    rintro ψ ⟨_, u, F, X, s, rfl, z, i, rfl, -⟩
    obtain ⟨x', f, b, p⟩ := X.data h6 hm s
    obtain rfl := h.eq (system h6 h8 h9 h10 hm X s z f b p) (b ▸ u)
    exact (n ⟨F, X, ⟨s, rfl, z, f, b, p⟩, i⟩).elim

end GeneralLinearForms.Least
