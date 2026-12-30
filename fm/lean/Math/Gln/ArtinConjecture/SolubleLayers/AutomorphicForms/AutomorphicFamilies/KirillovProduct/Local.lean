import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SchurOrthogonality.MirabolicPeriod
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SplitTestFunction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.Contragredient.Uniqueness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
noncomputable section
set_option maxHeartbeats 1000000
namespace ArtinSoluble.X.Kir
open MeasureTheory ComplexConjugate ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
variable {x : LocalCorrespondence.LF} {m n : ℕ}

def ConjugateSpace (V : Type) := V
instance {V} [i : AddCommGroup V] : AddCommGroup (ConjugateSpace V) := i
instance {V} [AddCommGroup V] [Module ℂ V] : Module ℂ (ConjugateSpace V) := Module.compHom V (starRingEnd ℂ)

theorem exists_conj (σ : LocalCorrespondence.Irr x n) : ∃ (τ : LocalCorrespondence.Irr x n) (e : τ.V ≃ₗ⋆[ℂ] σ.V), ∀ g y, e (τ.π g y) = σ.π g (e y) := by
  let e : ConjugateSpace σ.V ≃ₗ⋆[ℂ] σ.V := { Equiv.refl σ.V with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let π : Representation ℂ (x.G n) (ConjugateSpace σ.V) := ⟨⟨fun g => e.symm.toLinearMap.comp ((σ.π g).comp e.toLinearMap), by ext; simp⟩, fun _ _ => by ext; simp⟩
  let o : Subrepresentation π ≃o Subrepresentation σ.π :=
    ⟨⟨fun s => ⟨s.1.comap e.symm.toLinearMap, s.2⟩, fun s => ⟨s.1.comap e.toLinearMap, s.2⟩, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact ⟨⟨ConjugateSpace σ.V, π, σ.smooth, o.isSimpleOrder_iff.2 σ.irr⟩, e, fun _ _ => rfl⟩

theorem star_mem {σ τ : LocalCorrespondence.Irr x n} (e : τ.V ≃ₗ⋆[ℂ] σ.V) (h : ∀ g y, e (τ.π g y) = σ.π g (e y)) {ψ W} (k : W ∈ σ.Wh ψ) : star W ∈ τ.Wh ψ⁻¹ := by
  obtain ⟨Λ, y, k, rfl⟩ := k
  obtain ⟨y, rfl⟩ := e.surjective y
  refine ⟨(starLinearEquiv ℂ (A := ℂ)).toLinearMap.comp (Λ.comp e.toLinearMap), y, fun u a b z => ?_, funext fun g => by simp [h]⟩
  show conj (Λ (e _)) = _ * conj (Λ (e z))
  rw [h, k u a b, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj]

theorem conj_whittakerInnerProduct (W W' : x.G (m + 1) → ℂ) : conj (ip (v := x.v) W W') = ip (v := x.v) W' W := (conj_unipotentQuotientIntegral _).trans (by simp [ip, mul_comm])

theorem kirillovProduct_eq_mul_innerProduct (D : LocalCorrespondence.Ms x) (m) : ∃ κ ≠ 0, ∀ W W' : x.G (m + 1) → ℂ, kirD D W W' = κ * ip (v := x.v) W W' := by
  simpa only [Schur.diagEmbed_eq_blockEmbed, ip] using kirillovForm_eq_mul_unipotentQuotientIntegral D m

variable {D : LocalCorrespondence.Ms x} {σ : LocalCorrespondence.Irr x (m + 1)}

theorem Ok.form (o : Ok (v := x.v) (σ.Wh D.ψ)) (gen : σ.Generic) : ∃ (Λ : σ.V →ₗ[ℂ] ℂ) (B : σ.V →ₗ[ℂ] σ.V →ₗ⋆[ℂ] ℂ), Λ ≠ 0 ∧ σ.Wh D.ψ = .range (fun y g => Λ (σ.π g y)) ∧
    (∀ y z, ip (v := x.v) (fun g => Λ (σ.π g y)) (fun g => Λ (σ.π g z)) = B y z) ∧ (∀ g y z, B (σ.π g y) (σ.π g z) = B y z) ∧ ∀ y, B y y = 0 → y = 0 := by
  obtain ⟨_, ⟨Λ, y₀, h, rfl⟩, ne⟩ := gen D.ψ D.cont D.ne
  have Λ0 : Λ ≠ 0 := by rintro rfl; exact ne rfl
  let W (y g) := Λ (σ.π g y)
  have mem (y) : W y ∈ σ.Wh D.ψ := ⟨Λ, y, h, rfl⟩
  let B (y z) := ip (v := x.v) (W y) (W z)
  have add (a b c) : B (a + b) c = B a c + B b c := by
    have e : W (a + b) = W a + W b := by ext; simp [W]
    simpa only [← e] using o.add _ (mem a) _ (mem b) _ (mem c) (e ▸ mem _)
  have smul (a : ℂ) (b c) : B (a • b) c = a * B b c := by simp only [B, W, ip, map_smul, smul_eq_mul, mul_assoc]; exact intN_mul ..
  have sym (y z) : conj (B y z) = B z y := conj_whittakerInnerProduct ..
  refine ⟨Λ, .mk₂'ₛₗ _ _ B add smul (fun _ _ _ => by rw [← sym, add, map_add, sym, sym]) (fun _ _ _ => by rw [← sym, smul, map_mul, sym]; rfl), Λ0,
    subset_antisymm ?_ (Set.range_subset_iff.2 mem), fun _ _ => rfl, fun g y z => ?_, fun y z => ?_⟩
  · rintro _ ⟨Λ', y, h', rfl⟩
    obtain ⟨c, rfl⟩ := whittakerFunctionalUnique_holds x D.ψ D.cont D.ne _ σ Λ Λ' h h' Λ0
    exact ⟨c • y, by simp⟩
  · show B _ _ = B _ _
    simpa only [B, W, map_mul, Module.End.mul_apply] using o.inv _ (mem y) _ (mem z) g
  let R : Subrepresentation σ.π := ⟨LinearMap.ker (LinearMap.pi fun g => Λ ∘ₗ σ.π g), fun g y h => funext fun a => by simpa using congrFun h (a * g)⟩
  exact ((σ.irr.eq_bot_or_eq_top R).resolve_right fun e => ne (e.ge (x := y₀) trivial)).le (x := y) (o.zero _ (mem y) z)

theorem Ok.dual (o : Ok (v := x.v) (σ.Wh D.ψ)) (gen : σ.Generic) {σ'} (du : σ.IsDual σ') (W) : star W ∈ σ'.Wh D.ψ⁻¹ ↔ W ∈ σ.Wh D.ψ := by
  obtain ⟨Λ, B, Λ0, -, -, inv, zero⟩ := o.form gen
  obtain ⟨τ, e, he⟩ := exists_conj σ
  obtain ⟨f, hf⟩ := ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.dualUniq_holds x _ σ σ' τ du ⟨B.compl₂ e.toLinearMap, fun h => Λ0 (LinearMap.ext fun y => by
    rw [zero y (by simpa using LinearMap.congr_fun₂ h y (e.symm y))]; simp), by simp [he, inv]⟩
  obtain ⟨E, h⟩ : ∃ E : σ'.V ≃ₗ⋆[ℂ] σ.V, ∀ g y, E (σ'.π g y) = σ.π g (E y) := ⟨f.trans e, by simp [← he, hf]⟩
  exact ⟨fun k => by simpa using star_mem E.symm (fun g y => E.injective (by simp [h])) k, star_mem E h⟩

theorem average {J : Subgroup (x.G n)} (op : IsOpen (J : Set (x.G n))) (cp : IsCompact (J : Set (x.G n))) (D : LocalCorrespondence.Ms x) :
    ∃ C : ℂ, ∀ (σ : LocalCorrespondence.Irr x n) y, ∃ z, (∀ j ∈ J, σ.π j z = z) ∧ ∀ ξ : σ.V →ₗ[ℂ] ℂ, Z D (fun g => (J : Set (x.G n)).indicator 1 g * ξ (σ.π g y)) = ξ z ∧
      ((∀ j ∈ J, ξ (σ.π j y) = ξ y) → ξ z = C * ξ y) := by
  obtain ⟨C, -, hC⟩ := unipotent_integral_eq_const_mul_haar D n
  set H : x.G n → ℂ := (J : Set (x.G n)).indicator 1
  have cs : HasCompactSupport H := .intro cp fun _ h => Set.indicator_of_notMem h _
  have lc : IsLocallyConstant H := (LocallyConstant.charFn ℂ ⟨J.isClosed_of_isOpen op, op⟩).2
  refine ⟨C * ∫ g, H g ∂hG x n, fun σ y => ?_⟩
  have l : IsLocallyConstant (σ.π · y) := lc_right ((σ.smooth y).mem_nhds (by simp)) fun g a (h : _ = y) => by simp [h]
  obtain ⟨z, hz⟩ : ∃ z, ∀ ξ : σ.V →ₗ[ℂ] ℂ, C * ∫ g, H g * ξ (σ.π g y) ∂hG x n = ξ z := by
    obtain ⟨s, r, c, h⟩ := fsum cs _ lc l
    exact ⟨C • ∑ i ∈ s, c i • σ.π (r i) y, fun ξ => by simp [h ξ]⟩
  refine ⟨z, fun j m => Module.eval_apply_injective ℂ (LinearMap.ext fun ξ => ?_), fun ξ => ⟨(hC _ (lc.continuous.mul (l.comp ξ).continuous) cs.mul_right).trans (hz ξ), fun h => ?_⟩⟩
  · show (ξ ∘ₗ σ.π j) z = ξ z
    rw [← hz ξ, ← integral_mul_left_eq_self _ j, ← hz]
    have e (g) : H (j * g) = H g := by by_cases h : g ∈ J <;> simp [H, J.mul_mem_cancel_left m, h]
    simp only [e, map_mul]; rfl
  rw [← hz, mul_assoc, ← integral_mul_const]
  exact congrArg _ (congrArg _ (funext fun g => by by_cases m : g ∈ J <;> simp [H, m, h]))

theorem exists_J {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K : Subgroup H) (t : H) (h : IsOpen (K : Set H) ∧ CompactSpace K) :
    ∃ J : Subgroup H, IsOpen (J : Set H) ∧ IsCompact (J : Set H) ∧ ∀ g, g ∈ J ↔ t⁻¹ * g * t ∈ K :=
  let T := (Homeomorph.mulLeft t⁻¹).trans (.mulRight t)
  ⟨K.comap (MulAut.conj t).symm.toMonoidHom, T.isOpen_preimage.2 h.1, T.isCompact_preimage.2 (isCompact_iff_compactSpace.2 h.2), fun _ => Iff.rfl⟩

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

open Fr.SplitTestFunction in
theorem cut_eq {t : Q.x.G (m + 1)} {Φ c} (h : Shell Q t Φ c) {J : Subgroup (Q.x.G (m + 1))} (hJ : ∀ g, g ∈ J ↔ t⁻¹ * g * t ∈ RamanujanSelberg.KO Q.w (m + 1)) (g) : cut Φ g = c * (J : Set (Q.x.G (m + 1))).indicator 1 g := by
  have det : (t⁻¹.1 * g.1 * t.1).det = g.1.det := Matrix.det_units_conj' ..
  have mem : g ∈ (J : Set (Q.x.G (m + 1))) ↔ (∀ i j, ‖(t⁻¹.1 * g.1 * t.1) i j‖ ≤ 1) ∧ ‖g.1.det‖ = 1 := by
    rw [← det, ← Units.val_mul, ← Units.val_mul, SetLike.mem_coe, hJ]; generalize t⁻¹ * g * t = y; exact mem_maximalCompact_iff_norm
  replace h := h g.1
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator at h
  generalize t⁻¹.1 * g.1 * t.1 = M at *
  unfold cut
  by_cases k : g ∈ (J : Set (Q.x.G (m + 1)))
  · have s : InCentralPeriodShell g := by simpa only [mul_one] using (sd_mul (d := g) (mem.1 k).2).1.2 (sd_one m.succ_pos)
    rw [Set.indicator_of_mem k, if_pos s, h s.1 s.2, Pi.one_apply, if_pos]
    exact ⟨1, by rwa [Units.val_one, inv_one, one_smul, det, ← mem]⟩
  rw [Set.indicator_of_notMem k]
  split_ifs with s
  swap; simp
  rw [h s.1 s.2, if_neg]
  rintro ⟨z, a, b⟩
  rw [Matrix.det_smul, norm_mul, inv_pow, norm_inv, inv_mul_eq_one₀ (by simp), norm_pow, Fintype.card_fin, det] at b
  have z1 := Fr.SplitTestFunction.norm_eq_one (w := Q.w) z.ne_zero (s.1.trans_eq b.symm) (b.trans_le s.2)
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, z1, inv_one, one_mul] at a
  exact k (mem.2 ⟨a, by rw [← b, z1, one_pow]⟩)

theorem bv (t : Q.x.G (m + 1)) : ∃ a : ℂ, ∀ σ : LocalCorrespondence.Irr Q.x (m + 1), Ok (v := Q.x.v) (σ.Wh Q.D.ψ) → σ.Generic → ∃ W ∈ σ.Wh Q.D.ψ,
    (∀ X ∈ σ.Wh Q.D.ψ, (∀ j, t⁻¹ * j * t ∈ RamanujanSelberg.KO Q.w (m + 1) → ∀ g, X (g * j) = X g) → ∃ c : ℂ, X = c • W) ∧
    ∀ Φ c, Fr.SplitTestFunction.Shell Q t Φ c → ∀ σ', σ.IsDual σ' → Q.Bv Φ σ σ' (c * a / kirD Q.D W W * W 1 * conj (W 1)) := by
  have KO := (RamanujanSelberg.hkL k (m + 1) Q.w).1
  obtain ⟨J, op, cp, hJ⟩ := Kir.exists_J (H := Q.x.G (m + 1)) (RamanujanSelberg.KO Q.w (m + 1)) t (by rw [KO]; exact ⟨SymplecticTransfer.integralGLSubgroup_open .., inferInstanceAs (CompactSpace (SymplecticTransfer.IntegralGLSubgroup Q.w (Fin (m + 1))))⟩)
  obtain ⟨C, av⟩ := average op cp Q.D
  obtain ⟨p, -, hp⟩ := per_eq Q m
  obtain ⟨κ, κ0, hκ⟩ := kirillovProduct_eq_mul_innerProduct Q.D m
  refine ⟨conj p * C / κ, fun σ o gen => ?_⟩
  obtain ⟨Λ, B, -, rg, hB, inv, zero⟩ := o.form gen
  obtain ⟨e, fix, line⟩ : ∃ e, (∀ j ∈ J, σ.π j e = e) ∧ ∀ z, (∀ j ∈ J, σ.π j z = z) → ∃ c : ℂ, z = c • e := by
    by_cases! h : ∀ z, (∀ j ∈ J, σ.π j z = z) → z = 0
    · exact ⟨0, by simp, fun z f => ⟨0, by simp [h z f]⟩⟩
    obtain ⟨e, f, ne⟩ := h
    have tr {z} (f : ∀ j ∈ J, σ.π j z = z) (u : Q.x.G (m + 1)) (h : u ∈ SymplecticTransfer.IntegralGLSubgroup Q.w (Fin (m + 1))) : σ.π u (σ.π t⁻¹ z) = σ.π t⁻¹ z := by
      simpa using congrArg (σ.π t⁻¹) (f (t * u * t⁻¹) (by simpa [hJ, mul_assoc] using KO.ge h))
    exact ⟨e, f, fun z g => (ArtinGaloisProofs.FlathLocalFixedLines.sph_line σ _ _ (fun h => ne (by simpa using congrArg (σ.π t) h)) (tr f) (tr g)).imp fun c h => by simpa using congrArg (σ.π t) h⟩
  refine ⟨_, rg.ge ⟨e, rfl⟩, fun X h f => ?_, fun Φ c sh σ' du => ?_⟩
  · obtain ⟨z, rfl⟩ := rg.le h
    simp only [map_mul, Module.End.mul_apply] at f
    obtain ⟨c, rfl⟩ := line z fun j m => sub_eq_zero.1 (zero _ (by rw [← hB]; simp only [map_sub, f j ((hJ j).1 m), sub_self]; simp [ip, AutomorphicRepresentationsGL.intN]))
    exact ⟨c, by ext; simp⟩
  rw [hκ, hB]
  refine ⟨_, rg.ge ⟨(c * (conj p * C / κ) / (κ * B e e)) • e, rfl⟩, _, (o.dual gen du _).2 (rg.ge ⟨e, rfl⟩), fun W₁ h₁ W₂ h₂ => ?_, by simp⟩
  obtain ⟨W₂, rfl⟩ := star_involutive.surjective W₂
  obtain ⟨a, rfl⟩ := rg.le h₁
  obtain ⟨y, rfl⟩ := rg.le ((o.dual gen du _).1 h₂)
  obtain ⟨z, f, hz⟩ := av σ y
  obtain ⟨l, rfl⟩ := line z f
  have val := (hz (B.flip e)).2 fun j m => by simpa [fix j m] using inv j y e
  have st (X Y : Q.x.G (m + 1) → ℂ) : ip (v := Q.x.v) (star X) (star Y) = ip (v := Q.x.v) Y X := by simp [ip, mul_comm]
  rw [hκ, hκ, st, hB, hB, haarModCentre_eq_cut]
  refine .trans ?_ ((hz ((c * conj p) • B.flip a)).1.symm.trans (congrArg _ (funext fun g => ?_)))
  · by_cases h : e = 0
    · simp [h]
    have := mt (zero e) h
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, map_smul, smul_eq_mul] at val ⊢
    rw [eq_div_of_mul_eq this val]; field_simp
  have ct (X : _ → ℂ) : cut (fun s => Φ s * X s) g = cut Φ g * X g.1 := by simp only [cut, ite_mul, zero_mul]
  have pe : Q.SplitTestFunctionOfWhittaker (fun g => Λ (σ.π g a)) (star fun g => Λ (σ.π g y)) g.1 = p * ip (v := Q.x.v) (fun g => Λ (σ.π g a)) fun h => Λ (σ.π h (σ.π g y)) := by
    rw [phi_val, hp]; simp [ip, Schur.diagEmbed_eq_blockEmbed]
  rw [ct, cut_eq Q sh hJ, pe, map_mul, conj_whittakerInnerProduct, hB, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]; ring

end ArtinSoluble.X.Kir
