import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.PlaneRepresentation.EigenspaceProjector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.LinearFunctional

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.A
open Module Function TensorProduct ProPGrothendieck.AbsoluteGenusZero.N Polynomial
set_option maxHeartbeats 800000 in
theorem a4_holds : A4 := by
  intro l _ w m B G Z _ _ _ _ C π ρ n d i E a θ U L γ s c p2 πd πi dN ii idi rk ⟨e1, t, hE, ha⟩ kr hn nm id lq hH hI hs hc j j1 j0 j2 tl
  have pp : l.Prime := Fact.out
  have od : Odd (l ^ (m + 1)) := (pp.odd_of_ne_two p2).pow
  have t0 : θ ≠ 0 := t.ne_zero od.pos.ne'
  have ne : θ ≠ θ⁻¹ := fun e => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 ((dvd_pow_self l m.succ_ne_zero).trans (t.dvd_of_pow_eq_one 2 (by rw [sq]; exact (mul_eq_one_iff_eq_inv₀ t0).2 e))))
  have ne' := sub_ne_zero.2 ne
  rw [← map_pow, show d ^ (l ^ (m + 1) - 1) = d⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel od.pos, dN])] at ha
  rw [← map_pow] at e1
  have zl : (d ^ l ^ m) ^ l = 1 := by rw [← pow_mul, ← pow_succ, dN]
  have zl' : ρ (d ^ l ^ m) ^ l = 1 := by rw [← map_pow, zl, map_one]
  have sc : SemiconjBy i d d⁻¹ := show _ = _ by rw [← idi, mul_assoc, ii, mul_one]
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - (l : ℚ_[l])⁻¹ • ∑ k ∈ Finset.range l, ρ (d ^ l ^ m) ^ k := ⟨_, rfl⟩
  obtain ⟨P1, P2, P3⟩ := a4_P zl' hP
  have he : a 1 = (2 : ℚ_[l])⁻¹ • (P * (1 + ρ i)) := by
    have l0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
    rw [eq_inv_smul_iff₀ two_ne_zero]
    refine smul_right_injective _ l0 ?_
    simp only [hP, ← smul_mul_assoc, smul_sub, smul_inv_smul₀ l0]
    simp only [Algebra.smul_def, map_natCast, map_ofNat, mul_one, ← e1, ← mul_assoc]
    rw [(Nat.cast_commute l _).eq]
  have cP : ∀ δ, Commute δ d ∨ δ = i → Commute (ρ δ) P ∧ Commute (ρ δ) (ρ d + ρ d⁻¹) := by
    rintro δ (o | rfl)
    · exact ⟨hP ▸ (Commute.one_right _).sub_right ((Commute.sum_right _ _ _ fun k _ => ((o.pow_right _).map ρ).pow_right k).smul_right _), (o.map ρ).add_right (o.inv_right.map ρ)⟩
    · refine ⟨hP ▸ (Commute.one_right _).sub_right ((a4_S ρ zl (inv_pow d _ ▸ sc.pow_right _)).smul_right _), show _ = _ from ?_⟩
      rw [mul_add, add_mul, (sc.map ρ).eq, add_comm, (sc.inv_right.map ρ).eq, inv_inv]
  have cn : ∀ σ ∈ (C.H : Set B) ∪ C.I, ∀ e, Commute (ρ (n σ) * a 1) (a e) := fun σ o e => by
    obtain ⟨-, b, k⟩ := hn σ o
    have k : Commute (ρ (n σ)) P ∧ Commute (ρ (n σ)) (ρ d + ρ d⁻¹) := k.elim (cP _ <| .inl ·) fun k => by
      rw [← mul_one (n σ), ← ii, ← mul_assoc, map_mul]
      exact ⟨(cP _ (.inl k.2)).1.mul_left (cP _ (.inr rfl)).1, (cP _ (.inl k.2)).2.mul_left (cP _ (.inr rfl)).2⟩
    have k1 : Commute (ρ (n σ)) (a 1) := he ▸ (k.1.mul_right ((Commute.one_right _).add_right (b.map ρ))).smul_right _
    refine Commute.mul_left (a4_ind rk.1 hE (fun e => Commute (ρ (n σ)) (a e)) k1 (fun e o => ha e o ▸ k.2.mul_right k1) (fun _ _ x y => map_add a _ _ ▸ x.add_right y)
      (fun _ _ x y => map_mul a _ _ ▸ x.mul_right y) (fun q _ x => a4_q a q _ ▸ x.smul_right _) e) ((Commute.all _ _).map a)
  obtain ⟨R, r1, r2, hR⟩ : ∃ R : Subring (End ℚ_[l] (Fin w → ℚ_[l])), (∀ δ, π δ = 1 → ρ δ ∈ R) ∧ (∀ (q : ℚ) x, x ∈ R → (q : ℚ_[l]) • x ∈ R) ∧
      ∀ x ∈ R, ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = x v) ∧ ∀ j ∈ L, j ∘ₗ f ∈ L :=
    ⟨{ carrier := {x | ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = x v) ∧ ∀ j ∈ L, j ∘ₗ f ∈ L}
       zero_mem' := ⟨0, fun _ => rfl, by simp⟩
       one_mem' := ⟨1, fun _ => rfl, fun _ o => o⟩
       add_mem' := fun ⟨f, x, y⟩ ⟨f', x', y'⟩ => ⟨f + f', by simp [x, x'], fun j o => by rw [LinearMap.comp_add]; exact add_mem (y j o) (y' j o)⟩
       neg_mem' := fun ⟨f, x, y⟩ => ⟨-f, by simp [x], fun j o => by rw [LinearMap.comp_neg]; exact neg_mem (y j o)⟩
       mul_mem' := fun ⟨f, x, y⟩ ⟨f', x', y'⟩ => ⟨f * f', by simp [x, x'], fun j o => y' _ (y j o)⟩ },
      fun δ o => (hI δ (o ▸ one_mem _)).imp fun f x => ⟨x.1, fun j y => by simpa only [o, inv_one, C.mul.1, End.one_eq_id, LinearMap.id_comp] using x.2 j y⟩,
      fun q _ ⟨f, x, y⟩ => ⟨(q : ℚ_[l]) • f, by simp [x], fun j o => by rw [LinearMap.comp_smul]; exact L.smul_mem (q : RationalSubfieldOfPadics l) (y j o)⟩, fun _ o => o⟩
  have aR : ∀ e, a e ∈ R := by
    have k : a 1 ∈ R := by
      rw [he, hP]
      simpa only [Rat.cast_inv, Rat.cast_ofNat, Rat.cast_natCast] using r2 2⁻¹ _ (mul_mem (sub_mem (one_mem _) (r2 (l : ℚ)⁻¹ _ (sum_mem fun k (_ : k ∈ Finset.range l) => pow_mem (r1 (d ^ l ^ m) (by simp [πd])) k))) (add_mem (one_mem _) (r1 i πi)))
    exact a4_ind rk.1 hE (a · ∈ R) k (fun e o => ha e o ▸ mul_mem (add_mem (r1 d πd) (r1 _ (by simp [πd]))) k) (fun _ _ x y => map_add a _ _ ▸ add_mem x y)
      (fun _ _ x y => map_mul a _ _ ▸ mul_mem x y) fun q _ x => a4_q a q _ ▸ r2 q _ x
  have cz : ∀ δ, Commute δ d → ∀ v ∈ (ρ (d ^ l ^ m) - 1).range, ρ δ v ∈ (ρ (d ^ l ^ m) - 1).range := by
    rintro δ o _ ⟨x, rfl⟩
    exact ⟨_, (LinearMap.congr_fun (((o.pow_right _).map ρ).sub_right (Commute.one_right _)).eq x).symm⟩
  have ev : ∀ v, a 1 v = (2 : ℚ_[l])⁻¹ • (P v + ρ i (P v)) := fun v => by rw [he, mul_add, ← (cP i (.inr rfl)).1.eq, mul_one]; rfl
  have dm : finrank ℚ_[l] (ρ (d ^ l ^ m) - 1).range ≤ 2 * (l ^ m * (l - 1)) := by
    have := LinearMap.finrank_le_finrank_of_injective (f := ((a 1).rangeRestrict.prod ((a 1).rangeRestrict ∘ₗ ρ d)) ∘ₗ (ρ (d ^ l ^ m) - 1).range.subtype) ((injective_iff_map_eq_zero _).2 fun ⟨v, o⟩ e => by
      have x : a 1 v = 0 := congrArg (·.1.1) e
      have y : a 1 (ρ d v) = 0 := congrArg (·.2.1) e
      rw [ev, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), P2 _ (by first | exact o | exact cz d (.refl _) v o), add_comm, add_eq_zero_iff_eq_neg] at x y
      rw [← End.mul_apply, (sc.map ρ).eq, End.mul_apply, x, map_neg, neg_inj] at y
      have k : ∀ j : ℕ, ρ (d ^ (2 * j)) v = v := fun j => by
        rw [pow_mul, map_pow, End.pow_apply]
        exact iterate_fixed (by rw [sq, map_mul, End.mul_apply, ← y, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl) j
      obtain ⟨b, hb⟩ := od
      have q : ρ d v = v := by rw [← k b, ← End.mul_apply, ← map_mul, ← pow_succ', ← hb, dN, map_one, k b]; rfl
      exact Subtype.ext (lq_inj zl' o (show ρ _ v = v by rw [map_pow, End.pow_apply]; exact iterate_fixed q _)))
    have k := a4_deg rk.1 t od.pos ne hE
    rw [Nat.totient_prime_pow_succ pp, ← rk.2] at k
    rw [finrank_prod] at this
    omega
  have n1 : n 1 = 1 := by simpa using nm 1 (one_mem _) 1 (one_mem _)
  let G' := Subgroup.centralizer ({d} : Set G)
  have mG : ∀ δ, δ ∈ G' ↔ Commute δ d := fun δ => Subgroup.mem_centralizer_singleton_iff
  let H : Subgroup G' :=
    { carrier := {δ | π δ ∈ C.H ∧ n (π δ) = δ}
      one_mem' := by simp [n1]
      mul_mem' := fun x y => ⟨by simpa using mul_mem x.1 y.1, by rw [Subgroup.coe_mul, map_mul, nm _ x.1 _ y.1, x.2, y.2]⟩
      inv_mem' := fun x => ⟨by simpa using x.1, eq_inv_of_mul_eq_one_left (by rw [Subgroup.coe_inv, map_inv, ← n1, ← inv_mul_cancel (π _), nm _ (inv_mem x.1) _ x.1, x.2])⟩ }
  let C' := C.pb (π.comp G'.subtype) H fun σ o => (hn σ (.inl o)).elim fun x y => ⟨⟨n σ, (mG _).2 (y.2.resolve_right fun k => k.1 o)⟩, ⟨x.symm ▸ o, congrArg n x⟩, x⟩
  have hH' : ∀ δ ∈ C'.H, ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = ρ δ v) ∧ ∀ j ∈ L, j ∘ₗ f = C'.t δ ∘ₗ j := fun δ o => (hH _ o.1).imp fun f x => ⟨fun v => by rw [x.1, o.2], x.2⟩
  have hI' : ∀ δ ∈ C'.I, ∃ f : End ℚ_[l] U, (∀ v, (f v).1 = ρ δ v) ∧ ∀ j ∈ L, C'.t δ⁻¹ ∘ₗ j ∘ₗ f ∈ L := fun δ o => (hI _ o).imp fun f x => ⟨x.1, fun j y => by
    have := x.2 j y
    rwa [← map_inv] at this⟩
  let W := (ρ (d ^ l ^ m) - 1).range.comap U.subtype
  have : ∀ δ : G', ∃ g : End ℚ_[l] W, δ ∈ C'.H ∨ δ ∈ C'.I → ∀ v, (g v).1.1 = ρ δ v.1.1 := fun δ => by
    by_cases o : δ ∈ C'.H ∨ δ ∈ C'.I
    · obtain ⟨f, x⟩ : ∃ f : End ℚ_[l] U, ∀ v, (f v).1 = ρ δ v := o.elim (fun o => (hH' δ o).imp fun _ x => x.1) fun o => (hI' δ o).imp fun _ x => x.1
      exact ⟨f.restrict fun v y => show (f v).1 ∈ _ from x v ▸ cz _ ((mG _).1 δ.2) _ y, fun _ v => x _⟩
    · exact ⟨0, fun x => (o x).elim⟩
  choose g hg using this
  let d' : G' := ⟨d, (mG d).2 (.refl d)⟩
  have dI : d' ∈ C'.I := show π d ∈ C.I from πd ▸ one_mem _
  have le := Submodule.map_comap_le U.subtype (ρ (d ^ l ^ m) - 1).range
  have s' := hs s (.inl rfl)
  have so := lq_so s5_holds p2 C' (ρ.comp G'.subtype) U.subtype U.injective_subtype L id lq hH' hI' (d := d') (m := m) (N := 2) le_rfl dI
    (fun k => show C.t ((π.comp G'.subtype) _) = 1 by rw [map_zpow, show (π.comp G'.subtype) d' = 1 from πd, one_zpow, C.mul.1]) zl' (fun δ => ((mG _).1 δ.2).map ρ) j1 j0 j2
    (fun k => ⟨⟨γ k, (mG _).2 (hs _ (.inr ⟨k, rfl⟩)).2⟩, (hs _ (.inr ⟨k, rfl⟩)).1⟩) (fun k k' o => ⟨⟨s, (mG _).2 s'.2⟩, s'.1, C'.I.pow_mem s'.1 2, c, by
      fin_cases k <;> fin_cases k'
      exacts [(o rfl).elim, hc, fun x => hc x.symm, (o rfl).elim], fun k δ x _ => tl k δ (congrArg Subtype.val x)⟩) W.subtype W.injective_subtype g hg (fun u => by rw [Submodule.range_subtype]; rfl)
    ((Submodule.finrank_map_subtype_eq U W).ge.trans ((Submodule.finrank_mono le).trans dm))
  obtain ⟨rW, -, -, -, sep, -⟩ := s1_holds l G' Z W C' g _ _ _ _ _ so _ rfl
  have VU : ∀ x, P x ∈ U := fun x => U.map_subtype_le W ((Submodule.eq_of_le_of_finrank_le le (by rwa [Submodule.finrank_map_subtype_eq, rW])).ge (P1 x))
  have Pe : ∀ x, P (a 1 x) = a 1 x := fun x => P2 _ (he ▸ Submodule.smul_mem _ _ (P1 _))
  have eU : ∀ x, a 1 x ∈ U := fun x => Pe x ▸ VU _
  have un : ∀ δ, Injective (ρ δ) := fun δ => ((End.isUnit_iff _).1 ((Group.isUnit δ).map ρ)).1
  refine ⟨⟨rk, id, by rintro _ ⟨x, rfl⟩; exact eU x, fun σ o => ⟨by rw [mul_assoc, ← map_mul, mul_one], fun v x => un _ (x.trans (map_zero _).symm), cn σ o⟩, fun j o => ⟨lq j o, fun e => ?_, fun σ x v v' y b => ?_, fun σ x => ?_⟩⟩, ?_⟩
  · obtain ⟨f, x, y⟩ := hR _ (aR e)
    exact ⟨_, y j o, fun v v' b => congrArg j (Subtype.ext ((x v).trans b.symm))⟩
  · obtain ⟨f, f1, f2⟩ := hH σ x
    exact (congrArg j (Subtype.ext (by rw [b, f1, End.mul_apply, y]))).trans (LinearMap.congr_fun (f2 j o) v)
  · have k := (hn σ (.inr x)).1
    obtain ⟨f, f1, f2⟩ := hI _ (k.symm ▸ x)
    exact ⟨_, k ▸ f2 j o, fun v v' y b => congrArg (C.t σ⁻¹ <| j ·) (Subtype.ext (by rw [b, f1, End.mul_apply, y]))⟩
  let ρ' : G →* End ℂ_[l] (ℂ_[l] ⊗[ℚ_[l]] (Fin w → ℚ_[l])) := (End.baseChangeHom ℚ_[l] ℂ_[l] _).toRingHom.toMonoidHom.comp ρ
  have hρ : ∀ δ, (ρ δ).baseChange ℂ_[l] = ρ' δ := fun _ => rfl
  have ie : ρ i * a 1 = a 1 := by rw [he, mul_smul_comm, ← mul_assoc, (cP i (.inr rfl)).1.eq, mul_assoc, mul_add, ← map_mul, ii, map_one, mul_one, add_comm]
  have pv : ∀ v : pl a, (a 1).baseChange ℂ_[l] v = v ∧ ρ' i v = v ∧ ρ' d v + ρ' d⁻¹ v = (θ + θ⁻¹) • v.1 := fun v => by
    obtain ⟨x, y⟩ := (mem_plane_iff_eigenvector a rk.1 hE ha).1 v.2
    exact ⟨x, by rw [← x, ← End.mul_apply, ← hρ, ← LinearMap.baseChange_mul, ie], by rw [← y, LinearMap.baseChange_add]; rfl⟩
  have h1 : ρ' d * ρ' d⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h2 : ρ' d⁻¹ * ρ' d = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h3 := (sc.map ρ').eq
  have h4 := (sc.inv_right.map ρ').eq
  rw [inv_inv] at h4
  have vv := fun v : pl a => a4_v t0 h1 h3 (pv v).2.1 (pv v).2.2
  obtain ⟨p, hp⟩ : ∃ p : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] W, ∀ x, (p x).1.1 = P x := ⟨(P.codRestrict U VU).codRestrict W P1, fun _ => rfl⟩
  have bc : ∀ (φ ψ : (Fin w → ℚ_[l]) →ₗ[ℚ_[l]] Z) (A : End ℚ_[l] _), (∀ x, φ x = ψ (A x)) → ∀ u, φ.baseChange ℂ_[l] u = ψ.baseChange ℂ_[l] (A.baseChange ℂ_[l] u) := fun φ ψ A o u => by
    rw [show φ = ψ ∘ₗ A from LinearMap.ext o, LinearMap.baseChange_comp]; rfl
  obtain ⟨r, hr⟩ : ∃ r : (W →ₗ[ℚ_[l]] Z) →ₗ[ℚ_[l]] pl a →ₗ[ℂ_[l]] ℂ_[l] ⊗[ℚ_[l]] Z, ∀ j v, r j v = (j ∘ₗ p).baseChange ℂ_[l] (ρ' d v - θ⁻¹ • v.1) :=
    ⟨⟨⟨fun j => (j ∘ₗ p).baseChange ℂ_[l] ∘ₗ (ρ' d - θ⁻¹ • 1) ∘ₗ (pl a).subtype, fun _ _ => by rw [LinearMap.add_comp, LinearMap.baseChange_add, LinearMap.add_comp]⟩,
      fun _ _ => by simp only [LinearMap.smul_comp, LinearMap.baseChange_smul]; rfl⟩, fun _ _ => rfl⟩
  have pg : ∀ δ ∈ C'.I, ∀ x, g δ (p x) = p (ρ δ x) := fun δ o x => Subtype.ext (Subtype.ext (by
    rw [hg δ (.inr o), hp, hp]; exact LinearMap.congr_fun (cP _ (.inl ((mG _).1 δ.2))).1.eq x))
  have key := a4_so so r ?_ (θ := θ) (fun j => LinearMap.ext fun v => by rw [hr, bc _ (j ∘ₗ p) (ρ d) fun x => congrArg j (pg _ dI x), hρ, (vv v).1, map_smul, ← hr]; rfl)
    (fun D => ∀ f ∈ D, (∀ i, (C.q i).baseChange ℂ_[l] ∘ₗ f ∈ D) ∧ ∀ σ ∈ C.I, ∀ A, ActsOnPlaneAs a (ρ (n σ) * a 1) A → (C.t σ⁻¹).baseChange ℂ_[l] ∘ₗ f ∘ₗ A ∈ D)
    (fun k => ⟨LinearMap.llcomp _ _ _ _ ((C.q k).baseChange ℂ_[l]), fun j => LinearMap.ext fun v => by
      rw [hr, LinearMap.llcomp_apply, hr, LinearMap.comp_assoc, LinearMap.baseChange_comp]; rfl, fun D o y x => (o y x).1 k⟩) fun ⟨δ, o⟩ => ?_
  · have sp : ∀ (j : U →ₗ[ℚ_[l]] Z) (v : pl a), (j ∘ₗ (a 1).codRestrict U eU).baseChange ℂ_[l] v = ((j ∘ₗ W.subtype) ∘ₗ p).baseChange ℂ_[l] v := fun j v => by
      rw [bc _ ((j ∘ₗ W.subtype) ∘ₗ p) (a 1) fun x => congrArg j (Subtype.ext ((hp _).trans (Pe x)).symm), (pv v).1]
    have gd : ∀ δ, π δ = 1 → Commute δ d ∨ δ = i → ∀ j ∈ L, ∃ j' ∈ L, ∀ u, ((j' ∘ₗ W.subtype) ∘ₗ p).baseChange ℂ_[l] u = ((j ∘ₗ W.subtype) ∘ₗ p).baseChange ℂ_[l] (ρ' δ u) := fun δ x y j o => by
      obtain ⟨f, f1, f2⟩ := hR _ (r1 δ x)
      exact ⟨_, f2 j o, bc _ _ _ fun v => congrArg j (Subtype.ext ((f1 _).trans ((congrArg _ (hp v)).trans ((LinearMap.congr_fun (cP δ y).1.eq v).trans (hp _).symm))))⟩
    rw [show Submodule.span ℂ_[l] (r '' _) = Submodule.span ℂ_[l] (lp a L) from le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)] at key
    · exact ⟨key.1, fun D x y => by
        rcases key.2 D x y with e | e
        exacts [.inl e, .inr (e ▸ key.1)]⟩
    · rintro _ ⟨x, o, rfl⟩
      induction o using Submodule.span_induction with
      | mem _ o =>
        obtain ⟨j, o, -, rfl⟩ := o
        obtain ⟨j', o', e⟩ := gd d πd (.inl (.refl d)) j o
        refine Set.mem_of_eq_of_mem (LinearMap.ext fun v => ?_) (sub_mem (Submodule.subset_span ⟨eU, j', o', rfl⟩) (Submodule.smul_mem _ θ⁻¹ (Submodule.subset_span ⟨eU, j, o, rfl⟩)))
        rw [hr, map_sub, map_smul, ← e, ← sp, ← sp]; rfl
      | zero => simp
      | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
      | smul _ _ _ x => rw [Subfield.smul_def, map_smul]; exact Submodule.smul_of_tower_mem _ _ x
    · rintro _ ⟨_, j, o, rfl⟩
      obtain ⟨j', o', e⟩ := gd i πi (.inr rfl) j o
      refine (Submodule.smul_mem_iff _ ne').1 (Set.mem_of_eq_of_mem (LinearMap.ext fun v => ?_) (add_mem (Submodule.subset_span ⟨_, Submodule.subset_span ⟨j, o, 0, rfl⟩, rfl⟩)
        (Submodule.subset_span ⟨_, Submodule.subset_span ⟨j', o', 0, rfl⟩, rfl⟩)))
      rw [LinearMap.add_apply, hr, hr, e, ← map_add, (vv v).2, map_smul, ← sp]; rfl
  · have k := v1_rank (A := g d') od.pos (s1_irr l m) (by rw [← map_cyclotomic_int, ← algebraMap_int_eq, aeval_map_algebraMap, so.dk.2.2.2.1]) t
    obtain ⟨u, x, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := End.eigenspace ((g d').baseChange ℂ_[l]) θ) fun e => by
      rw [e, finrank_bot, zero_mul, rW, ← Nat.totient_prime_pow_succ pp] at k
      have := Nat.totient_pos.2 od.pos
      omega
    by_contra! o
    refine u0 (a4_sep sep u fun j y => smul_right_injective _ ne' ?_)
    obtain ⟨u', e⟩ : ∃ u', u' = (U.subtype ∘ₗ W.subtype).baseChange ℂ_[l] u := ⟨_, rfl⟩
    have b : ρ' d u' = θ • u' := by
      rw [e, ← map_smul, ← End.mem_eigenspace_iff.1 x, ← hρ, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
      exact congrArg (LinearMap.baseChange ℂ_[l] · u) (LinearMap.ext fun v => (hg _ (.inr dI) v).symm)
    obtain ⟨b1, b2, b3, b4⟩ := a4_u t0 h2 h3 h4 b
    have b5 := P3 _ u' (t.pow od.pos (pow_succ l m)) (by
      rw [hρ, map_pow]
      exact End.mem_eigenspace_iff.1 (by
        generalize l ^ m = j
        rw [End.mem_eigenspace_iff]
        induction j with
        | zero => simp
        | succ j f => rw [pow_succ, End.mul_apply, b, map_smul, f, smul_smul, pow_succ']))
    have b6 : a 1 * (1 + ρ i) = (1 + ρ i) * P := by
      rw [he, ((Commute.one_left P).add_left (cP i (.inr rfl)).1).eq, smul_mul_assoc, mul_assoc, ← mul_smul_comm, add_mul, one_mul, mul_add, ← map_mul, ii, map_one, mul_one, add_comm (ρ i), ← two_smul ℚ_[l], inv_smul_smul₀ two_ne_zero]
    have := LinearMap.congr_fun (o j y) ⟨u' + ρ' i u', (mem_plane_iff_eigenvector a rk.1 hE ha).2 ⟨by
      simpa only [LinearMap.baseChange_mul, LinearMap.baseChange_add, LinearMap.baseChange_one, End.mul_apply, LinearMap.add_apply, End.one_apply, b5, hρ] using congrArg (LinearMap.baseChange ℂ_[l] · u') b6, by
      rw [LinearMap.baseChange_add, LinearMap.add_apply, hρ, hρ, map_add, map_add, b, b1, b2, b3]; module⟩⟩
    rw [hr, LinearMap.zero_apply, b4, map_smul, e, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show (j ∘ₗ p) ∘ₗ U.subtype ∘ₗ W.subtype = j from
      LinearMap.ext fun v => congrArg j (Subtype.ext (Subtype.ext ((hp _).trans (P2 _ v.2))))] at this
    exact this.trans (smul_zero _).symm
  obtain ⟨x, y, -⟩ := hn (π δ) (.inr o)
  obtain ⟨b, hb⟩ := a4_k t0 ρ' ii idi (δ := δ) (kr (by simp [x])) ((mG _).1 δ.2) y ne'
  let A : End ℂ_[l] (pl a) := ((ρ (n (π δ)) * a 1).baseChange ℂ_[l]).restrict fun v k => (Submodule.mem_iInf _).2 fun e => by
    rw [End.mem_eigenspace_iff, ← End.mul_apply, ← LinearMap.baseChange_mul, ← (cn (π δ) (.inr o) e).eq, LinearMap.baseChange_mul, End.mul_apply, End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 k e), map_smul]
  refine ⟨b • LinearMap.llcomp _ _ _ _ ((C.t (π δ)⁻¹).baseChange ℂ_[l]) ∘ₗ LinearMap.lcomp _ _ A, fun j => LinearMap.ext fun v => ?_, fun D q f k => D.smul_mem b ((q f k).2 _ o A fun _ => rfl)⟩
  show _ = b • (C.t (π δ)⁻¹).baseChange ℂ_[l] (r j (A v))
  rw [hr, hr, show (A v).1 = ρ' (n (π δ)) v from (LinearMap.congr_fun (LinearMap.baseChange_mul _ _) _).trans (congrArg _ (pv v).1), ← map_smul, ← map_smul, ← hb _ (pv v).2.1 (pv v).2.2,
    ← map_inv, bc _ (C.t (π δ⁻¹) ∘ₗ j ∘ₗ p) (ρ δ) fun z => congrArg (C.t (π δ⁻¹) <| j ·) (pg δ o z), LinearMap.baseChange_comp]
  rfl
end ProPGrothendieck.FourPuncturedLine.A
