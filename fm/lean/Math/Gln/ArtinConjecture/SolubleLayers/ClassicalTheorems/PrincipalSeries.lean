import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.IntertwiningOperator
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.GeometricLemmaBits
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PrincipalSeries.Bruhat
namespace ArtinSoluble.ClassicalResults
open L L.Multivectors Filter Topology
open Jacquet (co unip)
variable {p : ℕ} [hp : Fact p.Prime] {N : ℕ}

theorem PS.irreducible {K V : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [AddCommGroup V] [Module ℂ_[p] V]
    {ρ : Representation ℂ_[p] (GL (Fin N) K) V} {ev} (I : IsInd ρ ev (BorelSubgroup N K))
    (one : ∀ b ∈ BorelSubgroup N K, (∀ k, b.val k k = 1) → ∀ x v, ev (b * x) v = ev x v) {X : (Fin N → Kˣ) →* ℂ_[p]ˣ}
    (hX : ∀ t v, ev (Jacquet.diag t) v = X t * ev 1 v) (π : C.Rec.Unif p K) {md : Kˣ →* ℂ_[p]ˣ}
    (hmd : ∀ (c : Kˣ) (m : ℤ), ‖(c : K)‖ = ‖π.π‖ ^ m → md c = ((p : ℂ_[p]) ^ π.f) ^ (-m)) (gen : Function.Injective (cl X md))
    {M : Submodule ℂ_[p] V} (hM : ∀ g, ∀ v ∈ M, ρ g v ∈ M) (ne : ∃ v ∈ M, ev 1 v ≠ 0) (f : V) : f ∈ M := by
  classical
  have := C.Rec.LF.ultra p K; have := C.Rec.LF.proper p K
  have := (isCompact_Cpt (N := N) (K := K)).locallyCompactSpace_of_mem_nhds_of_group (isOpen_Cpt.mem_nhds (one_mem _))
  have all (σ : Equiv.Perm (Fin N)) : ∃ ℓ Y, IsEig ρ ℓ Y ∧ (∃ v ∈ M, ℓ v ≠ 0) ∧ ∀ k, cl Y md k = cl X md (σ k) := by
    have E : IsEig ρ (ev 1) X := ⟨fun k l c b v => by
      have h := mem_unip.1 (Jacquet.elementary_mem_unipotent c b)
      simpa [I.right] using one _ h.1 h.2 1 v, by simpa [I.right] using hX⟩
    rcases N with _ | n
    · exact ⟨_, _, E, ne, finZeroElim⟩
    induction σ using Submonoid.induction_of_closure_eq_top_right (Equiv.Perm.mclosure_swap_castSucc_succ n) with
    | one => exact ⟨_, _, E, ne, fun _ => rfl⟩
    | mul_right σ τ hτ ih =>
      obtain ⟨i, rfl⟩ := hτ
      obtain ⟨ℓ, Y, E, ne, e⟩ := ih
      have lt : i.castSucc < i.succ := Fin.castSucc_lt_succ
      obtain ⟨ℓ', Y', E', ne', e'⟩ := E.exists_swap lt (fun v => by simpa using (I.smooth v).eventually_eq 1) π hmd
        (by rw [e, e]; exact gen.ne (σ.injective.ne lt.ne)) hM ne rfl
      exact ⟨ℓ', Y', E', ne', fun k => (e' k).trans (e _)⟩
  choose ℓ Y E nz hY using all
  obtain ⟨w, hw, bru⟩ := bruhat N K
  obtain ⟨U, mono, cpt, un, small, conj⟩ := exists_filtration N π.ne π.lt
  have cov z : ∃ x ∈ Finset.univ.image w, ∃ m, Same (BorelSubgroup N K) (U m) x z :=
    let ⟨σ, b, hb, u, hu, e⟩ := bru z; let ⟨m, hm⟩ := (un u).1 hu; ⟨w σ, by simp, m, b, hb, u, hm, e⟩
  have top : M ⊔ co ρ (unip N K) = ⊤ := by
    obtain ⟨t, ht, sp⟩ := I.exists_gens mono cpt isClosed_univ (by simp) (fun z _ => cov z) (co ρ (unip N K))
      (fun m u hu => Jacquet.sub_mem_co ((un u).2 ⟨m, hu⟩)) fun v h => by simp [I.inj v (h · trivial)]
    by_contra H
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 H)
    replace hφ := sup_le_iff.1 hφ
    have : LinearIndependent ℂ_[p] fun (o : Option (Equiv.Perm (Fin N))) (v : t) => (o.elim φ ℓ) v := by
      refine Fintype.linearIndependent_iff.2 fun c h => ?_
      have z : c none • φ + ∑ σ, c (some σ) • ℓ σ = 0 := by
        refine LinearMap.ker_eq_top.1 (top_unique (sp.ge.trans (sup_le (Jacquet.co_unip_le fun i j lt b m => ?_) (Submodule.span_le.2 fun v hv => ?_))))
        · have := LinearMap.sub_mem_ker_iff.1 (hφ.2 (Jacquet.sub_mem_co (Jacquet.elementary_mem_unipotent lt b) m))
          simp [this, fun σ => (E σ).el i j lt]
        · simpa using congrFun h ⟨v, hv⟩
      have c0 σ : c (some σ) = 0 := by
        obtain ⟨v, hv, n⟩ := nz σ
        have li := (linearIndependent_monoidHom (Fin N → Kˣ) ℂ_[p]).comp (fun σ => (Units.coeHom _).comp (Y σ)) fun a b e =>
          Equiv.ext fun k => gen (by rw [← hY, ← hY, (MonoidHom.cancel_left Units.coeHom_injective).1 e])
        refine (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun σ => c (some σ) * ℓ σ v) (funext fun t => ?_) σ)).resolve_right n
        have : φ (ρ (Jacquet.diag t) v) = 0 := hφ.1 (hM _ v hv)
        simpa [this, fun σ => (E σ).diag, mul_assoc, mul_comm (ℓ _ v)] using LinearMap.congr_fun z (ρ (Jacquet.diag t) v)
      exact Option.forall.2 ⟨by simpa [c0, φ0] using z, c0⟩
    have a := this.fintype_card_le_finrank
    have b := ht.trans Finset.card_image_le
    simp at a b
    omega
  obtain ⟨v, -, v0⟩ := ne
  refine (I.exists_bumps mono cpt cov (Finset.forall_mem_image.2 fun σ _ m n => ?_) (Finset.forall_mem_image.2 fun σ _ m u hu b v => ?_) hM
    (fun v => ?_) v0 small).elim fun _ h => I.eq_top isOpen_Cpt isCompact_Cpt small hM h f
  · obtain ⟨t, h⟩ := conj m n
    exact ⟨_, fun k l c => (hw σ _ k l).trans (Matrix.diagonal_apply_ne (fun i => (t i : K)) (σ.injective.ne c.ne')), h⟩
  · simpa using one _ b (fun k => (hw σ u k k).trans ((mem_unip.1 ((un u).2 ⟨m, hu⟩)).2 _)) (w σ) v
  · refine (Submodule.mem_iSup_of_directed (fun m => M ⊔ co ρ (U m)) (Monotone.directed_le fun a b le =>
      sup_le_sup_left (Jacquet.co_mono (SetLike.coe_mono (mono le))) M)).1 (SetLike.le_def.1 (top.ge.trans ?_) Submodule.mem_top)
    refine sup_le (le_iSup_of_le 0 le_sup_left) (Jacquet.co_le fun u hu v => ?_)
    obtain ⟨m, hm⟩ := (un u).1 hu
    exact Submodule.mem_iSup_of_mem m (Submodule.mem_sup_right (Jacquet.sub_mem_co (SetLike.mem_coe.2 hm) v))

variable {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem PS.modul_unif (π : C.Rec.Unif p K) (c : Kˣ) (m : ℤ) (h : ‖(c : K)‖ = ‖π.π‖ ^ m) : modul (c : K) = ((p : ℂ_[p]) ^ π.f) ^ (-m) := by
  have : ‖Algebra.norm ℚ_[p] (c : K)‖ = ‖(c : K)‖ ^ Module.finrank ℚ_[p] K := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod, ← AlgHom.card ℚ_[p] K (PadicAlgCl p)]
    exact Finset.prod_eq_pow_card fun σ _ => congrArg spectralValue
      ((minpoly.algHom_eq σ σ.injective c.1).trans (minpoly.algHom_eq K.val K.val.injective c.1).symm)
  rw [Padic.norm_eq_zpow_neg_valuation (by simp), h, ← zpow_natCast, zpow_comm, zpow_natCast, eq_inv_of_mul_eq_one_left π.norm_pow,
    inv_zpow', ← zpow_natCast, ← zpow_mul, zpow_right_inj₀ (by exact_mod_cast hp.out.pos) (by exact_mod_cast hp.out.ne_one)] at this
  rw [modul, this, zpow_mul, zpow_natCast]

theorem principalSeries_irreducible {η : Fin N → Kˣ →* ℂ_[p]ˣ} (_h : SmoothChars η) (gen : Generic η) {f f' : GL (Fin N) K → ℂ_[p]}
    (hf : InPrincipalSeries η f) (ne : f ≠ 0) (hf' : InPrincipalSeries η f') : f' ∈ Submodule.span ℂ_[p] (Set.range fun y g => f (g * y)) := by
  obtain ⟨π⟩ : Nonempty (C.Rec.Unif p K) := inferInstance
  have := C.Rec.LF.proper p K
  obtain ⟨md, hmd⟩ : ∃ md : Kˣ →* ℂ_[p]ˣ, ∀ u, md u = modul (u : K) := ⟨MonoidHom.toHomUnits ⟨⟨fun u => modul u.1, by simp [modul]⟩,
    by simp [modul, Padic.valuation_mul, zpow_add₀ (NeZero.ne (p : ℂ_[p])), mul_comm]⟩, fun _ => rfl⟩
  let V : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p]) :=
    { carrier := {f | (∀ᶠ y in 𝓝 1, ∀ g, f (g * y) = f g) ∧ ∀ b d, Upper b d → ∀ g, f (b * g) = Multivectors.borel η true d * f g}
      zero_mem' := by simp
      add_mem' := fun x y => ⟨(x.1.and y.1).mono fun _ h => by simp [h], fun b d h => by simp [x.2 b d h, y.2 b d h, mul_add]⟩
      smul_mem' := fun c _ x => ⟨x.1.mono fun _ h => by simp [h], fun b d h => by simp [x.2 b d h, mul_left_comm c]⟩ }
  have mem {f} (h : InPrincipalSeries η f) : f ∈ V :=
    let ⟨c, hc⟩ := h.smooth; ⟨mem_of_superset (hasBasis_cong.mem c) fun y hy => congrFun (hc y hy), h.left⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation ℂ_[p] (GL (Fin N) K) V, ∀ y v, (ρ y v).1 = fun g => v.1 (g * y) := by
    have st y v (h : v ∈ V) : LinearMap.funLeft ℂ_[p] ℂ_[p] (· * y) v ∈ V :=
      ⟨((Continuous.tendsto' (f := (y⁻¹ * · * y)) (by fun_prop) 1 1 (by simp)).eventually h.1).mono fun z e g => by
        simpa [mul_assoc] using e (g * y), fun b d u g => by simpa [mul_assoc] using h.2 b d u (g * y)⟩
    exact ⟨⟨⟨fun y => LinearMap.restrict _ (st y), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩, fun _ _ => rfl⟩
  have I : PS.IsInd ρ (fun x => LinearMap.proj x ∘ₗ V.subtype) (PS.BorelSubgroup N K) := by
    refine ⟨Jacquet.Smooth.locallyConstant fun v => v.2.1.mono fun y h => Subtype.ext ((hρ y v).trans (funext h)), fun x g v => congrFun (hρ g v) x,
      fun b hb => ?_, fun v h => Subtype.ext (funext h), fun S h1 h2 v => ⟨⟨S.indicator v.1, ?_, fun b d u g => ?_⟩, fun _ => rfl⟩,
      PS.isClosed_Bor, _, PS.isCompact_Cpt, PS.iwasawa⟩
    · have n := Finset.prod_ne_zero_iff.1 (Matrix.det_of_upperTriangular hb ▸ b.det_ne_zero)
      exact ⟨_, fun x v => v.2.2 b (fun k => .mk0 _ (n k (Finset.mem_univ k))) ⟨hb, fun _ => rfl⟩ x⟩
    · filter_upwards [h1, v.2.1] with y a b g
      by_cases c : g ∈ S <;> simp [a, b, c]
    · by_cases c : g ∈ S <;> simp [h2 b u.1, v.2.2 b d u, c]
  let X : (Fin N → Kˣ) →* ℂ_[p]ˣ := ∏ k : Fin N, (md ^ k.rev.1 * η k).comp (Pi.evalMonoidHom (fun _ => Kˣ) k)
  have cX k : PS.cl X md k = η k := by
    rw [← QuotientGroup.mk_mul_of_mem (η k) (Subgroup.npow_mem_zpowers md k.rev.1)]
    refine congrArg QuotientGroup.mk (MonoidHom.ext fun s => ?_)
    rw [MonoidHom.comp_apply, MonoidHom.finset_prod_apply, Fintype.prod_eq_single k fun l n => by simp [n]]
    simp [mul_comm]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ne
  refine PS.irreducible I (X := X) (md := md) (M := (Submodule.span ℂ_[p] (Set.range fun y g => f (g * y))).comap V.subtype)
    (fun b hb d x v => ?_) (fun t v => ?_) π (fun c m h => (hmd c).trans (PS.modul_unif π c m h)) (fun i j e => by_contra fun n => ?_) (fun y v hv => ?_)
    ⟨ρ x ⟨f, mem hf⟩, Submodule.subset_span ⟨x, (hρ x ⟨f, mem hf⟩).symm⟩, by simpa [hρ] using hx⟩ ⟨f', mem hf'⟩
  · simpa [Multivectors.borel, modul] using v.2.2 b 1 ⟨hb, d⟩ x
  · simpa [Multivectors.borel, X, hmd] using v.2.2 (Jacquet.diag t) t ⟨Matrix.blockTriangular_diagonal _, Matrix.diagonal_apply_eq _⟩ 1
  · rw [cX, cX, QuotientGroup.eq_iff_div_mem] at e
    obtain ⟨r, e⟩ := e
    obtain ⟨u, hu⟩ := gen i j n r
    simp [← mul_eq_of_eq_div e, hmd] at hu
  · rw [Submodule.mem_comap, Submodule.subtype_apply, hρ]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] (· * y)) hv)
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨y * z, funext fun g => by simp [mul_assoc]⟩

end ArtinSoluble.ClassicalResults
