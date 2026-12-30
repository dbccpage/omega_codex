import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.PullbackAlongGroupMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open PadicSections.G (EquivariantMatrixRingMap.comp EquivariantMatrixRingMap.one EquivariantMatrixRingMap.spec)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
theorem lq_ext {s t : ConstantPreservingAut₃ Ω F} (h : s.σ = t.σ) : s = t := by cases s; cases t; cases h; rfl
theorem lq_mul (T : PicardTorsionBasis l Ω F) {s s' t : ConstantPreservingAut₃ Ω F} (h : t.σ = s.σ * s'.σ) : ms T t = ms T s * ms T s' := by
  rw [ms, (((Pf.tm_holds₂ l Ω F T).2.2.2 s s' t).2 h).1, EquivariantMatrixRingMap.comp]
theorem lq_one (T : PicardTorsionBasis l Ω F) {s : ConstantPreservingAut₃ Ω F} (h : s.σ = 1) : ms T s = 1 := by
  rw [ms, (((Pf.tm_holds₂ l Ω F T).2.2.2 s s s).1 h).1, EquivariantMatrixRingMap.one]
theorem lq_chi [IsAlgClosed Ω] (j : Ω →+* ℂ_[l]) {g : Ω ≃+* Ω} {σ : Au l} (h : ∀ c, j (g c) = σ (j c)) : cyclotomicCharacter Ω l g = cyclotomicCharacter ℂ_[l] l σ := by
  have : CharZero Ω := j.charZero
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (l ^ n)
  have z' := z.map_of_injective j.injective
  refine z'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec l σ _ z'.pow_eq_one, ← map_pow, ← cyclotomicCharacter.spec l g _ z.pow_eq_one, h]
theorem lq_det (s6 : S6) (l2 : l ≠ 2) {b : ConstantFieldWithResidueMap l Ω κ} (ff : IsFunField Ω F) (T : PicardTorsionBasis l Ω F) {z s : ConstantPreservingAut₃ Ω F} {σ : Au l} (oz : AutLiesOver b z 1) (os : AutLiesOver b s σ) (zl : ms T z ^ l = 1) (c : Commute (ms T s) (ms T z))
    (g : End ℚ_[l] (ms T z - 1).range) (hg : ∀ v, (g v).1 = ms T s v) {n : ℕ} (r : finrank ℚ_[l] (ms T z - 1).range = 2 * n) : algebraMap _ ℂ_[l] g.det = chi σ ^ n := by
  have := b.ok.1.1
  have : CharZero Ω := b.j.charZero
  obtain ⟨J, -, j0, hJ⟩ := Pf.wp_holds₂ l Ω F T (.inl this) ff (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have k : ∀ s σ, AutLiesOver b s σ → ∃ M, ms T s = Matrix.toLin' M ∧ (M.map (algebraMap _ _)).transpose * J * M.map (algebraMap _ _) = chi σ • J := fun s σ ⟨f, a, e⟩ =>
    ⟨_, rfl, (hJ s f a).trans (by rw [PadicSections.G.ArtinSchreierPicard.ch, lq_chi b.j e]; rfl)⟩
  obtain ⟨Z, e, a⟩ := k z 1 oz
  obtain ⟨M, e', a'⟩ := k s σ os
  have q : ms T z - 1 = (Z - 1).toLin' := by rw [e, map_sub, Matrix.toLin'_one]; rfl
  rw [e, e'] at c
  rw [e] at zl
  rw [e'] at hg
  generalize ms T z - 1 = Y at g hg r q
  subst q
  exact s6 l _ J Z M _ g n l2 j0 (Matrix.toLin'.injective (by rw [Matrix.toLin'_pow, Matrix.toLin'_one]; exact zl)) (a.trans (by simp [chi]))
    a' (Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_mul]; exact c.eq)) hg r
set_option maxHeartbeats 800000 in
theorem lq_of (s1 : S1) (s2 : S2) (s3 : S3) (s4 : S4) (s5 : S5) (s6 : S6) (pk : CurveActionAssembly) : CurveActionMainStatement := by
  classical
  rintro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac G _ π s k₀ d m N t x w V g _ rfl ht hs pd dn lf hV rk td ⟨γ, hγ⟩
  choose! σ σ1 hσ using hγ
  let r : G →* F ≃+* F := .mk' (fun γ => (s γ).σ) fun γ => (hs γ).2.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G →* End ℚ_[l] (Fin T.w → ℚ_[l]), ∀ γ, ρ γ = ms T (s γ) := ⟨⟨⟨fun γ => ms T (s γ), lq_one T r.map_one⟩, fun γ γ' => lq_mul T (r.map_mul γ γ')⟩, fun _ => rfl⟩
  have dc : ∀ γ, Commute (ρ γ) (ρ d) := fun γ => by
    rw [Commute, SemiconjBy, ← map_mul, hρ, hρ, hρ]; exact lq_mul T ((r.map_mul γ d).trans (hs γ).2.2.2.1.eq)
  have zl : (s (d ^ l ^ m)).σ ^ l = 1 := (congrArg (· ^ l) (r.map_pow d _)).trans ((pow_mul _ _ _).symm.trans dn)
  have zl' : ρ (d ^ l ^ m) ^ l = 1 := by rw [← map_pow, hρ]; exact lq_one T ((r.map_pow _ _).trans zl)
  have oz : AutLiesOver b (s (d ^ l ^ m)) 1 := by simpa [pd] using (hs (d ^ l ^ m)).1
  have dk : IsCommutingOrderPrimeAut τ t k₁ (s (d ^ l ^ m)) := ⟨let ⟨f, a, e⟩ := oz; fun c => (a c).trans (congrArg _ (b.j.injective (e c))), zl, (hs _).2.1, fun σ o => by
    obtain ⟨γ, -, e⟩ := lf σ o
    rw [← e, show (s (d ^ l ^ m)).σ = _ from r.map_pow d _]
    exact ((hs γ).2.2.2.1.pow_right _).eq⟩
  obtain ⟨S, sf, sI, sd, sγ, sσ⟩ : ∃ S : Set G, S.Finite ∧ (∀ I : Subgroup (Au l), (∀ σ, σ ∈ I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ) → S ⊆ I.comap π) ∧ d ∈ S ∧ (∀ i, (γ i).1 ∈ S) ∧ ∀ i j, i ≠ j → σ i j ^ N ∈ S :=
    ⟨insert d (Set.range (fun i => (γ i).1) ∪ (fun e : _ × _ => σ e.1 e.2 ^ N) '' {e | e.1 ≠ e.2}), Set.toFinite _, fun I h => by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨e, n, rfl⟩)
      · exact show π _ ∈ I from pd ▸ I.one_mem
      · exact (h _).2 (γ i).2
      · exact (I.comap π).pow_mem ((h _).2 (σ1 _ _ n)) _, .inl rfl, fun i => .inr (.inl ⟨i, rfl⟩), fun i j n => .inr (.inr ⟨(i, j), n, rfl⟩)⟩
  have key : ∀ (k : FinitePadicSubfield l) (E : Type) [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E) (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)), k₁.1 ≤ k.1 → (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) →
      IsStableMapLattice (T := T) (U := U) b C τ L t → HasTailMap₂ b C L t (s (d ^ l ^ m)) x w → ∃ (H : Subgroup G) (h : _) (le : V ≤ U), (∀ γ, γ ∈ H ↔ IsIsometryFixingField k (π γ) ∧ s γ = τ (π γ)) ∧
        (C.pb π H h).DeterminantHypotheses g (Submodule.span _ {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}) S d m N := by
    intro k E _ _ C U L k1 hC ⟨a1, a2, a3, a4⟩ ⟨j, j1, j0, j2, j3⟩
    have g1 : ∀ σ ∈ C.H, IsIsometryFixingField k₁ σ := fun σ o => ⟨((hC σ).1.1 o).1, fun c n => ((hC σ).1.1 o).2 c (k1 n)⟩
    let τ₀ : C.H.comap π →* F ≃+* F := .mk' (fun γ => (τ (π γ)).σ) fun γ γ' => (congrArg (fun σ => (τ σ).σ) (π.map_mul γ γ')).trans (ac.mul _ _ (g1 _ γ.2) (g1 _ γ'.2))
    let H := ((r.comp (C.H.comap π).subtype).eqLocus τ₀).map (C.H.comap π).subtype
    have hH : ∀ γ, γ ∈ H ↔ π γ ∈ C.H ∧ s γ = τ (π γ) := fun γ => ⟨by rintro ⟨γ, o, rfl⟩; exact ⟨γ.2, lq_ext o⟩, fun o => ⟨⟨γ, o.1⟩, congrArg ConstantPreservingAut₃.σ o.2, rfl⟩⟩
    have h : ∀ σ ∈ C.H, ∃ γ ∈ H, π γ = σ := fun σ o => let ⟨γ, e, f⟩ := lf σ (g1 σ o); ⟨γ, (hH γ).2 (e ▸ ⟨o, f⟩), e⟩
    have b3 : ∀ γ ∈ H, ∃ g : End ℚ_[l] U, (∀ v, U.subtype (g v) = ρ γ (U.subtype v)) ∧ ∀ j ∈ L, j ∘ₗ g = C.t (π γ) ∘ₗ j := fun γ o => by rw [hρ, ((hH γ).1 o).2]; exact a3 _ ((hH γ).1 o).1
    have b4 : ∀ γ ∈ C.I.comap π, ∃ g : End ℚ_[l] U, (∀ v, U.subtype (g v) = ρ γ (U.subtype v)) ∧ ∀ j ∈ L, C.t (π γ⁻¹) ∘ₗ j ∘ₗ g ∈ L := fun γ o => by rw [hρ, map_inv]; exact a4 _ o _ (hs γ).1 (hs γ).2.1
    have so := fun (W : Type) [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] => lq_so (W := W) s5 l2 (C.pb π H h) ρ U.subtype U.injective_subtype L a1 a2 b3 b4 (sI _ fun σ => (hC σ).2) sd
      (fun n => show C.t (π _) = 1 by rw [map_zpow, pd, one_zpow, C.mul.1]) zl' dc j1 j0 (fun v o => j2 v (hρ _ ▸ o)) (fun i => ⟨_, sγ i⟩) fun i i' n =>
        let ⟨a, e, f⟩ := hσ i i' n; ⟨σ i i', (hC _).2.2 (σ1 _ _ n), sσ _ _ n, a, e, fun y δ o u v v' q => j3 _ u _ (hs δ).1 (hs δ).2.1 (f y δ o).1 (f y δ o).2 v v' (hρ δ ▸ q)⟩
    rw [hρ, ← hV] at so
    have : ∀ γ, ∃ f : End ℚ_[l] ↥(U ⊓ V), γ ∈ H ∨ γ ∈ C.I.comap π → ∀ v, (f v).1 = ρ γ v := fun γ => by
      by_cases o : γ ∈ H ∨ γ ∈ C.I.comap π
      · obtain ⟨f, e⟩ : ∃ f : End ℚ_[l] U, ∀ v, U.subtype (f v) = ρ γ (U.subtype v) := o.elim (fun o => (b3 γ o).imp fun _ => And.left) fun o => (b4 γ o).imp fun _ => And.left
        exact ⟨(ρ γ).restrict fun v n => ⟨Set.mem_of_eq_of_mem (e ⟨v, n.1⟩).symm (f _).2, Set.mem_of_eq_of_mem (hρ γ ▸ ((hs γ).2.2.2.2 ⟨v, n.2⟩).symm) (g γ ⟨v, n.2⟩).2⟩, fun _ _ => rfl⟩
      · exact ⟨0, fun n => (o n).elim⟩
    choose f hf using this
    have le : V ≤ U := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (rk.trans (s1 l _ _ _ _ _ _ _ _ _ _ (so _ (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _) f hf
      (fun u => ⟨fun ⟨v, e⟩ => e ▸ v.2.2, fun o => ⟨⟨u, u.2, o⟩, rfl⟩⟩) ((Submodule.finrank_mono inf_le_right).trans rk)) _ rfl).1.ge))
    exact ⟨H, h, le, fun γ => (hH γ).trans (and_congr_left' (hC _).1), so _ _ (Submodule.inclusion_injective le) g (fun γ _ v => hρ γ ▸ (hs γ).2.2.2.2 v) (fun u => ⟨fun ⟨v, e⟩ => e ▸ v.2, fun o => ⟨⟨u, o⟩, rfl⟩⟩) rk⟩
  obtain ⟨k, E, _, _, C, U, L, -, -, k1, hC, a1, a4, -⟩ := pk l Ω κ F b a ε k₁ τ T l2 ss ac F τ T k₀ t x w _ t 0 Fin.elim0 ac ht ht dk td fun i => i.elim0
  obtain ⟨H, h, le, hH, so⟩ := key k E C U L k1 hC a1 a4
  have sI' : ∀ γ ∈ insert 1 S, PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π γ) := fun γ o => (hC _).2.1 (o.elim (fun e => e ▸ (C.I.comap π).one_mem) fun o => so.dk.1 o)
  have fr := (s1 l _ _ _ _ _ _ _ _ _ _ so _ rfl).1
  refine ⟨fr, fun W o => s2 l _ _ _ _ _ _ _ _ _ _ so W fun γ _ => o γ, fun A f n o => s3 l _ _ _ _ _ _ _ _ _ _ so A f n fun y q =>
    ⟨fun γ u => (o y q γ).2 ⟨((hH γ).1 u).1.1, fun c n => ((hH γ).1 u).1.2 c (k1 n)⟩ ((hH γ).1 u).2, fun γ _ => (o y q γ).1⟩, fun F' _ _ τ' T' t' n Ψ ac' ht' n0 hΨ hA => ?_⟩
  clear so hH le h H a4 a1 hC k1 L U C
  have := (sf.insert 1).fintype
  choose s' A o1 o2 o3 o4 o5 using fun γ : ↥(insert 1 S) => hA γ (sI' γ γ.2)
  choose a' Na N0 co ea using o3
  let e := Fintype.equivFin (↥(insert 1 S) × Fin n × Fin n)
  obtain ⟨k, E, _, _, C, U, L, U', L', k1, hC, a1, a4, ⟨b1, b2, b3, b4⟩, b5, b6, b7⟩ := pk l Ω κ F b a ε k₁ τ T l2 ss ac F' τ' T' k₀ t x w _ t' _ (fun i => a' (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2) ac' ht ht' dk td fun i => co _ _ _
  obtain ⟨H, h, le, hH, so⟩ := key k E C U L k1 hC a1 a4
  obtain ⟨-, d2, -, ⟨f1, J, f2, f3⟩, -⟩ := s1 l _ _ _ _ _ _ _ _ _ _ so _ rfl
  choose! c c1 c2 using id h
  have eq : ∀ ψ ∈ Ψ, ∀ γ ∈ H, ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i) := fun ψ o γ u => (hΨ ψ o).2 γ ⟨((hH γ).1 u).1.1, fun c n => ((hH γ).1 u).1.2 c (k1 n)⟩ ((hH γ).1 u).2
  have sp := fun ψ (o : ψ ∈ Ψ) i => b5 _ (fun σ => g (c σ)) (LinearMap.proj i ∘ₗ ψ) ⟨fun σ u => f1 _ (c1 σ u), J, fun i σ u => (f2 i _ (c1 σ u)).trans (congrArg (C.t · ∘ₗ J i) (c2 σ u)), f3⟩
    fun σ u => LinearMap.ext fun v => (eq ψ o _ (c1 σ u) v i).trans (by rw [c2 σ u]; rfl)
  let up : (Fin n → U') →ₗ[ℚ_[l]] Fin n → Fin T'.w → ℚ_[l] := U'.subtype.compLeft _
  have ui : Injective up := fun y y' o => funext fun i => Subtype.ext (congrFun o i)
  have lift : ∀ ψ ∈ Ψ, ∃ ψ' : V →ₗ[ℚ_[l]] Fin n → U', up ∘ₗ ψ' = ψ := fun ψ o => ⟨.pi fun i => (LinearMap.proj i ∘ₗ ψ).codRestrict U' fun v => (sp ψ o i v).1, rfl⟩
  let cu : (V →ₗ[ℚ_[l]] Fin n → U') →ₗ[ℚ_[l]] V →ₗ[ℚ_[l]] Fin n → Fin T'.w → ℚ_[l] := LinearMap.llcomp _ _ _ _ up
  let Ψ' := Ψ.comap cu
  have wl : ⨆ ψ ∈ Ψ, ψ.range ≤ (⨆ ψ ∈ Ψ', LinearMap.range ψ).map up := iSup₂_le fun ψ o => by
    obtain ⟨ψ, rfl⟩ := lift ψ o
    rintro _ ⟨v, rfl⟩
    exact ⟨_, Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem o ⟨v, rfl⟩), rfl⟩
  obtain ⟨ψ, p1, p0, p2⟩ := exists_ne_zero_comp_proj_mem s4 s5 so L' b1 b2 Ψ' (fun o => n0 (eq_bot_iff.2 fun ψ u => by
      obtain ⟨ψ, rfl⟩ := lift ψ u
      rw [show ψ = 0 from o.le u]; exact zero_mem _))
    (fun ψ o => ⟨(hΨ _ o).1, fun i => ⟨fun v u => Subtype.ext ((sp _ o i v).2 u), fun j u γ q => by
      obtain ⟨f, e1, e2⟩ := b3 _ ((hC _).1.2 ((hH γ).1 q).1)
      exact LinearMap.ext fun v => (congrArg j (Subtype.ext ((eq _ o γ q v i).trans (e1 _).symm))).trans (LinearMap.congr_fun (e2 j u) _)⟩⟩) fun γ q => by
      obtain ⟨f, e1, e2⟩ := b4 _ ((hC _).2.2 (sI' γ q)) _ (o1 ⟨γ, q⟩) (o2 _)
      have mi : Injective (ms T' (s' ⟨γ, q⟩)) := (injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T' _)
      have fs : Surjective f := LinearMap.injective_iff_surjective.1 fun y y' o => Subtype.ext (mi (by rw [← e1, ← e1, o]))
      have au : ∀ i j y, A ⟨γ, q⟩ i j y ∈ U' := fun i j y => by
        obtain ⟨z, -, o⟩ := wl (o5 ⟨γ, q⟩ y j)
        obtain ⟨z', u⟩ := fs (z i)
        exact mi ((e1 z').symm.trans ((congrArg _ u).trans (congrFun o i))) ▸ z'.2
      refine ⟨fun i j => f ∘ₗ (A ⟨γ, q⟩ i j).restrict fun y _ => au i j y, fun i j y u => ?_, fun ψ o v i => Subtype.ext ((o4 ⟨γ, q⟩ _ o v i).trans ?_), fun y j => ?_⟩
      · have := L'.smul_mem (Na ⟨γ, q⟩ i j : RationalSubfieldOfPadics l)⁻¹ (b6 (e (⟨γ, q⟩, i, j)) (Na ⟨γ, q⟩ i j • (A ⟨γ, q⟩ i j).restrict fun y _ => au i j y) (fun v => by simp only [e.symm_apply_apply, ea]; rfl) _ (e2 y u))
        rw [LinearMap.comp_smul, ← Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics l), inv_smul_smul₀ (Int.cast_ne_zero.2 (N0 _ i j)), ← map_inv] at this
        exact this
      · rw [AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun j _ => (e1 ⟨_, au i j _⟩).symm
      · obtain ⟨z, u, o⟩ := wl (o5 ⟨γ, q⟩ y j)
        exact Set.mem_of_eq_of_mem (ui (o.trans (funext fun i => (e1 ⟨_, au i j _⟩).symm))).symm u
  subst hV
  obtain ⟨n', hn⟩ : ∃ n', finrank ℚ_[l] (ms T (s (d ^ l ^ m)) - 1).range = 2 * n' := fr ▸ ((((Fact.out : l.Prime).even_sub_one l2).mul_left _).mul_left _).two_dvd
  have mem : ∀ y ∈ Submodule.span (RationalSubfieldOfPadics l) {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}, ∃ j ∈ L, y = j ∘ₗ Submodule.inclusion le := fun y o => Submodule.span_induction (fun _ ⟨j, a, _, b⟩ => ⟨j, a, b⟩) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, f, rfl⟩; exact ⟨_, add_mem b f, rfl⟩) (by rintro c _ _ ⟨a, b, rfl⟩; exact ⟨_, L.smul_mem c b, rfl⟩) o
  obtain ⟨y, y1, y2⟩ := exists_linearIndependent_mem_of_rank_span _ (4 * n') (d2.trans (by rw [← fr, hn]; omega))
  choose y' y3 y4 using fun i => mem _ (y1 i)
  have pw : ∀ i : ℕ, (up ∘ₗ ψ) ∘ₗ g (d ^ i) ∈ Ψ := fun i => by
    induction i with
    | zero => rw [pow_zero, map_one]; exact p1
    | succ i o => rw [pow_succ, map_mul]; exact (hΨ _ o).1
  have zi : Injective ⇑(g (d ^ l ^ m) - 1) := (injective_iff_map_eq_zero _).2 fun v o => Subtype.ext (lq_inj (hρ _ ▸ zl') v.2 (((hs _).2.2.2.2 v).symm.trans (congrArg _ (sub_eq_zero.1 o))))
  refine ⟨_, sub_mem (pw (l ^ m)) p1, fun o => p0 (LinearMap.ext fun v => ?_), fun i => ?_⟩
  · obtain ⟨v, rfl⟩ := LinearMap.injective_iff_surjective.1 zi v
    exact ui (((up ∘ₗ ψ).map_sub _ _).trans ((LinearMap.congr_fun o v).trans up.map_zero.symm))
  · obtain ⟨φ, n₁, n1, cr, hφ⟩ := b7 _ le (fun σ => g (c σ)) n' (LinearMap.proj i ∘ₗ ψ) rfl hn (fun σ o => by
      have u := (hC σ).1.2 o
      refine ⟨lq_det s6 l2 ac.ff.2.1 T oz ((congrArg (AutLiesOver b (s (c σ))) (c2 σ u)).mp (hs (c σ)).1) (hρ _ ▸ zl') (by rw [← hρ, ← hρ, map_pow]; exact (dc _).pow_right _) _ (hs _).2.2.2.2 hn, fun v => ⟨?_, ?_⟩⟩
      · rw [(hs _).2.2.2.2, ((hH _).1 (c1 σ u)).2, c2 σ u]
      · exact (eq _ p1 _ (c1 σ u) v i).trans (by rw [c2 σ u]; rfl)) ⟨fun q => ⟨_, y3 q⟩, funext y4 ▸ y2⟩ fun j o => mem _ (p2 j o i)
    refine ⟨φ, n₁, n1, cr, fun v => (hφ v ((g (d ^ l ^ m) - 1) v) (congrArg (· - v.1) ((hs _).2.2.2.2 v))).trans ?_⟩
    exact congrArg (fun y => T'.b (n₁ • y i)) ((up ∘ₗ ψ).map_sub _ _)
end ProPGrothendieck.AbsoluteGenusZero.N
