import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.BasePoints
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.ParallelFoot
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ JetLifting IsLocalRing Function
open RingHom (ker)
open Lo (sb)
variable {p m n c k : ℕ} [Fact p.Prime] {O B B' : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing B] [Algebra O B] [IsCNL B]
  [CommRing B'] [Algebra O B'] [IsCNL B'] {𝔞 : Ideal (PlainUniversalRing O D Empty n)} {b : Fin m → D.K.G}

theorem ker_le (h : IsBasis S b) (π : PlainUniversalRing O D Empty n →ₐ[O] B) (onto : Surjective π) {s : _ →ₐ[O] MvPowerSeries _ B} (l : IsLift S s ((IsScalarTower.toAlgHom O B _).comp π))
    (e : ∀ a, s (cen O b a) = .X a) : ker s ≤ lifts S (ker π) := fun r m =>
  Lo.mem_of_forall_isLocalHom_eq_zero (FlaggedLoci.noeth (I := sols O n S) (le_sup_left.trans le_sup_left) inferInstance) fun R _ _ _ f lf le => by
    obtain ⟨φ, c⟩ : ∃ φ : B →ₐ[O] R, φ.comp π = f.comp (plainToLadder O D n) := ⟨_, π.liftOfSurjective_comp onto (f.comp (plainToLadder O D n)) fun _ m => (lifts_le.1 le).2 m⟩
    have : IsLocalHom φ := ⟨onto.forall.2 fun a u => (IsUnit.of_map (f.comp (plainToLadder O D n)) a (by rwa [← c])).map π⟩
    have mem : ∀ a, f (cen O b a) ∈ maximalIdeal R := by rintro ⟨_ | _, _⟩ u <;> exact Ser.X_mem _ (lf.1 _ u)
    let := φ.toRingHom.toAlgebra
    have := IsScalarTower.of_algHom φ
    obtain ⟨σ, x⟩ := exists_eval (R := B) _ _ mem
    have k := Iwasawa.Adic.series_ext ⊥ (F := (residue R).comp (φ.toRingHom.comp MvPowerSeries.constantCoeff)) (F' := (residue R).comp σ.toRingHom) (by simp)
      (fun a => congrArg (residue R) (σ.commutes a).symm) fun a => by simp [x, (residue_eq_zero_iff _).2 (mem a)]
    have : IsLocalHom (σ.restrictScalars O) := ⟨fun a u => MvPowerSeries.isUnit_iff_constantCoeff.2 (.of_map φ _ (.of_map (residue R) _
      ((congrArg (fun F => IsUnit (F a)) k).mpr (u.map (residue R)))))⟩
    rw [← h.lift_ext (s' := f) (l.map (σ.restrictScalars O)) ⟨lf, (lifts_le.1 le).1, c.symm.trans (AlgHom.ext fun a => (σ.commutes (π a)).symm)⟩
      fun a => (congrArg σ (e a)).trans (x a)]
    exact (congrArg σ m).trans (map_zero σ)

theorem sub_cen (le : c + k ≤ n) (i) : ∃ u : (PlainUniversalRing O D Empty n)ˣ, ∀ j, subMap O D.K n c k (cen O b (i, j)) = cen O b (i, Summands₂.ed le j) * plainToLadder O D n u := by
  have mem (a : ElementCoordinate n) : a.val (Sum.elim ((uP O D Empty n).x ∘ b) (uP O D Empty n).j i) ∈ maximalIdeal _ := by
    obtain i | v := i
    exacts [Lo.uP_co (.inl (.x (b i) a)), Lo.uP_co (.inl (.j v a))]
  have y : (Sum.elim ((uP O D Empty n).x ∘ b) (uP O D Empty n).j i).y.map (plainToLadder O D n) = (Sum.elim ((uS O D.K n).x ∘ b) (uS O D.K n).j i).y := by
    have := congrArg (fun P : Pl D _ _ _ => (Sum.elim (P.x ∘ b) P.j i).y) (map_plainToLadder (O := O) (D := D) (n := n))
    cases i <;> exact this
  refine ⟨(Summands₂.isUnit_mn (t := (uP O D Empty n).t) (j := c + k) mem).ringInverse.unit, fun j => ?_⟩
  have e : subMap O D.K n c k (cen O b (i, j)) = (submatrixElement c k (uS O D.K n).t (Sum.elim ((uS O D.K n).x ∘ b) (uS O D.K n).j i)).e j := by
    have := congrArg (fun P : Sol D.K _ _ => (Sum.elim (P.x ∘ b) P.j i).e j) (map_subMap (O := O) (D := D) le)
    cases i <;> exact this
  have : IsLocalHom (plainToLadder O D n).toRingHom := ⟨(Ser.isLocalHom_ser (plainToLadder O D n)).1⟩
  rw [e, Summands₂.submatrixElement_e, Summands₂.blockParameter_eq le, IsUnit.unit_spec, ← y, ← show plainToLadder O D n ∘ (uP O D Empty n).t = (uS O D.K n).t from funext (f_t map_plainToLadder)]
  exact congrArg (cen O b (i, Summands₂.ed le j) * ·) ((Summands₂.map_inverse (plainToLadder O D n).toRingHom _).trans (congrArg _ (Summands₂.map_orderMinor _ _ _))).symm

theorem sub_plainToLadder (le : c + k ≤ n) : (subMap O D.K n c k).comp (plainToLadder O D k) = (plainToLadder O D n).comp (sb O D n c k) := JetLifting.hom_ext _ _ <| by
  rw [JetLifting.map_comp, JetLifting.map_comp, map_plainToLadder, map_plain, map_subMap le, plain_sub le, ← map_plainToLadder, Lo.universalSolution_map_eq_sub le]
  exact (Pl.sub_map (plainToLadder O D n).toRingHom ⟨(Ser.isLocalHom_ser (plainToLadder O D n)).1⟩ _).symm

theorem summand_le (h : IsBasis S b) (le : c + k ≤ n) (π : PlainUniversalRing O D Empty n →ₐ[O] B) (π' : PlainUniversalRing O D Empty k →ₐ[O] B') [IsLocalHom π] (onto : Surjective π') (φ : B' →ₐ[O] B)
    (inj : Injective φ) (eq : ∀ a, φ (π' a) = π (sb O D n c k a)) (g : Good S (ker π)) (g' : Good S (ker π')) (fl : Cond.all O k {} S ≤ summand (lifts S (ker π)) c k) :
    summand (lifts S (ker π)) c k ≤ lifts S (ker π') := by
  let ι := (Fin m ⊕ WildPrime D.K) × Fin k
  have (B : Type) [CommRing B] [IsCNL B] : IsCNL (MvPowerSeries ι B) := {}
  have (B : Type) [CommRing B] [Algebra O B] : IsLocalHom (IsScalarTower.toAlgHom O B (MvPowerSeries ι B)) := ⟨fun a u => u.map MvPowerSeries.constantCoeff⟩
  have : IsLocalHom π' := ⟨(IsLocalHom.of_surjective π'.toRingHom onto).1⟩
  have lφ : IsLocalHom φ := ⟨onto.forall.2 fun a u => (IsUnit.of_map (π.comp (sb O D n c k)) a (by rwa [eq] at u)).map π'⟩
  have : IsLocalHom (MvPowerSeries.mapAlgHom (σ := ι) φ) := ⟨fun a u => MvPowerSeries.isUnit_iff_constantCoeff.2 (lφ.1 _ (u.map MvPowerSeries.constantCoeff))⟩
  have X (B : Type) [CommRing B] [IsCNL B] (a) : .X a ∈ maximalIdeal (MvPowerSeries ι B) := fun u => by simpa using u.map MvPowerSeries.constantCoeff
  obtain ⟨s', l', e'⟩ := h.exists_lift ((IsScalarTower.toAlgHom O B' (MvPowerSeries ι B')).comp π') (g'.mono fun a (m : π' a = 0) => by simp [m]) _ (X B')
  choose u hu using sub_cen (O := O) (b := b) le
  obtain ⟨s, l, e⟩ := h.exists_lift ((IsScalarTower.toAlgHom O B (MvPowerSeries ι B)).comp π) (g.mono fun a (m : π a = 0) => by simp [m])
    (fun a => (∑ j with Summands₂.ed le j = a.2, MvPowerSeries.X (σ := ι) (R := B) (a.1, j)) * (IsScalarTower.toAlgHom O B (MvPowerSeries ι B)).comp π ↑(u a.1)⁻¹)
    fun a => Ideal.mul_mem_right _ _ (Ideal.sum_mem _ fun j _ => X B (a.1, j))
  have ls : lifts S (ker π) ≤ ker s := lifts_le.2 ⟨l.le, fun a (m : π a = 0) => (AlgHom.congr_fun l.eq a).trans (by simp [m])⟩
  have := l.loc
  have E := h.lift_ext (s' := s.comp (subMap O D.K n c k)) (l'.map (MvPowerSeries.mapAlgHom φ)) ⟨inferInstance, fun _ m => ls (fl m), by
      rw [AlgHom.comp_assoc, sub_plainToLadder le, ← AlgHom.comp_assoc, l.eq]
      exact AlgHom.ext fun a => ((MvPowerSeries.map_C φ.toRingHom (π' a)).trans (congrArg _ (eq a))).symm⟩ fun ⟨i, j⟩ => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, e', hu, map_mul, e, ← s.comp_apply, l.eq, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one,
      Finset.sum_eq_single_of_mem j (by simp) fun a m ne => (ne (by simpa [Fin.ext_iff] using m)).elim]
    exact MvPowerSeries.map_X _ _
  exact fun r m => ker_le h π' onto l' e' (MvPowerSeries.ext fun d => (map_eq_zero_iff φ inj).1 (congrArg (MvPowerSeries.coeff d) ((AlgHom.congr_fun E r).trans (ls m))))

theorem summand_lifts (h : Based S) (le : c + k ≤ n) (q : 𝔞.IsPrime) (g : Good S 𝔞) (g' : Good S (𝔞.comap (sb O D n c k))) (fl : Cond.all O k {} S ≤ summand (lifts S 𝔞) c k) :
    summand (lifts S 𝔞) c k = lifts S (𝔞.comap (sb O D n c k)) := by
  refine le_antisymm ?_ (lifts_le.2 ⟨fl, fun a m => Set.mem_of_eq_of_mem (s := lifts S 𝔞) (AlgHom.congr_fun (sub_plainToLadder le) a) ((lifts_le.1 le_rfl).2 (Ideal.mem_comap.1 m))⟩)
  obtain ⟨m, b, h⟩ := h
  have ps {n} {𝔞 : Ideal (PlainUniversalRing O D Empty n)} (g : Good S 𝔞) : plainSolutionIdeal O 0 D.K.G S ≤ 𝔞 := g.elim fun _ h => le_sup_left.trans (h.2.2.1.trans h.1)
  obtain ⟨B, _, _, _, π, _, rfl, -⟩ := exists_quot std_zero_G.isCNL_quotient_plainSolutionIdeal₂ (ps g) q.ne_top
  have := (std_zero_G (D := D) (n := k)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  have : IsCNL (_ ⧸ ker (π.comp (sb O D n c k))) := Smo.isCompleteNoetherianLocal_quotient_of_le (ps g') le_rfl (q.comap _)
  have e : ker (Ideal.Quotient.mkₐ O (ker (π.comp (sb O D n c k)))) = (ker π).comap (sb O D n c k) := Ideal.mk_ker
  rw [← e] at g' ⊢
  exact summand_le h le π _ (Ideal.Quotient.mkₐ_surjective O _) _ (Ideal.kerLiftAlg_injective _) (Ideal.kerLiftAlg_mk (π.comp (sb O D n c k))) g g' fl
end ArtinAllFields.EF.LocalAtP.ParallelFoot
