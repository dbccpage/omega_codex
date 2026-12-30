import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubeChains.Existence
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubeChains.BrauerQuotient
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotientChains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.OrdinarySystems
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.SmithTheory.TubeChains
open Ch ArtinAllFields.Cx
variable {p N : ℕ} {K L R G Q Q' Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G]
  [MulSemiringAction G K] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}
  {θ₀ : Torus N K →* Equiv.Perm Q₀} {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n : Equiv.Perm Q} {χ : Torus N L →* Rˣ} {χ₀ : Torus N K →* Rˣ}
  {B : BuildingTube N K G} {U : B.P → GA L N → Q → Prop} {f : GA L N → Q → R}

theorem galoisActVertex_triv (h : ∀ a : K, σ • a = a) (v : B.V) : B.galoisActVertex σ v = v :=
  Vx.ext (Units.ext (Matrix.ext fun _ _ => h _)) (by simp [BuildingTube.galoisActVertex, B.triv σ h])

theorem inside (e : GeneralLinearOver K N →* GA L N) (act : ∀ γ x a q, U (B.act γ x) (e γ * a) q ↔ U x a q) (V) (π : Submodule R (GA L N → Q → R)) :
    Inside (B.sys e U (coef S V π)) (coef S V π) := by
  refine ⟨⟨fun v => by ext1 <;> simp [BuildingTube.actVx], fun γ δ v => by ext1 <;> simp [BuildingTube.actVx, mul_assoc, Set.image_image],
    fun γ v h => mul_eq_right.1 (congrArg Vx.g h), fun γ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun f => by funext a q; simp,
    fun γ δ f => by funext a q; simp [mul_assoc], fun t s _ le f h => ?_, fun _ _ _ _ => le_rfl, fun γ s f h => ?_,
    by rintro γ s _ (rfl : _ = 0); exact rfl⟩, fun _ => inf_le_left, fun _ _ => id⟩ <;> rw [B.mem_sub] at h ⊢
  · exact ⟨h.1, fun a q n => (h.2 a q n).imp fun x k => ⟨fun v m => k.1 v (le m), k.2⟩⟩
  refine ⟨BorelIwasawa.coef_left h.1 _, fun a q n => ?_⟩
  obtain ⟨x, sh, u⟩ := h.2 ((e γ)⁻¹ * a) q n
  exact ⟨B.act γ x, List.forall_mem_map.2 fun v m => ⟨x, sh v m, rfl⟩, by rwa [← act γ, mul_inv_cancel_left] at u⟩

theorem inside_core (V) (π : Submodule R (GA K N → Q₀ → R)) : Inside (B.core X (coef T V π)) (coef T V π) := inside X.emb (fun _ _ _ _ => .rfl) V π

theorem finite_shares {r} (good : B.IsGood X T r) {s : List B.V} (ne : s ≠ []) : {x | Shares s x}.Finite := by
  obtain ⟨c, mono, -⟩ := good.rank
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s ne
  exact .of_finite_image (Set.toFinite (c '' _)) fun x a y b e => by_contra fun n =>
    (v.chain (a v m) (b v m) n).elim (fun l => (mono (l.lt_of_ne n)).ne e) fun l => (mono (l.lt_of_ne' n)).ne' e

variable (U) in
def cutoff (s : List B.V) : Module.End R (GA L N → Q → R) := LinearMap.mulLeft R fun a q => if ∃ x, Shares s x ∧ U x a q then 1 else 0

theorem cutoff_apply (s a q) : cutoff U s f a q = if ∃ x, Shares s x ∧ U x a q then f a q else 0 := boole_mul ..

theorem cutoff_eq {e s} {𝒮 : Submodule R (GA L N → Q → R)} (h : f ∈ (B.sys e U 𝒮).sub s) : cutoff U s f = f := by
  funext a q
  rw [cutoff_apply, ite_eq_left_iff, eq_comm]
  exact not_imp_comm.1 ((B.mem_sub.1 h).2 a q)

theorem plain_smul (γ δ : GeneralLinearOver L N) : Vx.plain (γ * δ) = γ • (Vx.plain δ : SubspaceFlagVertex L N) := Vx.ext rfl (Set.image_empty _).symm

theorem isMap_aug (𝒮 : Submodule R (GA K N → Q₀ → R)) : (B.core X 𝒮).IsMap (X.sys 𝒮 .univ) id (fun v => .plain v.g) id :=
  ⟨fun _ _ => plain_smul .., fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ h => h.1,
    by rintro s - _ - (rfl : _ = 0); exact Submodule.zero_mem _⟩

theorem isMap_up (𝒮 : Submodule R (GA L N → Q → R)) : (B.tube Y i U 𝒮).IsMap (Y.sys 𝒮 .univ) (generalLinearEmbeddingMap i) (fun v => .plain (generalLinearEmbeddingMap i v.g)) id :=
  ⟨fun _ _ => by rw [Side.sys_act, ← plain_smul, ← map_mul]; rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ h => h.1,
    by rintro s - _ - (rfl : _ = 0); exact Submodule.zero_mem _⟩

variable [Fact p.Prime] [MulSemiringAction G L] (t : B.IsTube Y S i σ U n θ) (h : IsFix X T Y S i σ θ₀ θ m n) (res : IsRes T S i σ χ₀ χ)

include t in
theorem comap {θ' : Torus N L →* Equiv.Perm Q'} {n' : Equiv.Perm Q'} (π : Q' → Q) (eqv : ∀ t q, π (θ' (part S ∘ t) q) = θ (part S ∘ t) (π q))
    (comm : ∀ q, π (n' q) = n (π q)) : B.IsTube Y S i σ (fun x a q => U x a (π q)) n' θ' := by
  have o : IsOver Y S θ' Y S θ (.id L) π := ⟨by ext; simp, by ext; simp, fun t q => by rw [eqv, ideleMap, finiteAdeleEmbeddingMap_id]; rfl⟩
  obtain ⟨F, c, hF⟩ : ∃ F : Space Y S θ' → Space Y S θ, Continuous F ∧ ∀ a q, F (.mk Y S θ' a q) = .mk Y S θ a (π q) :=
    ⟨_, InducedSpace₂.continuous_map o 1, fun a q => by simp only [InducedSpace₂.map_of o, one_mul, adelicGeneralLinearMap_id]⟩
  exact ⟨fun x => (t.clopen x).elim fun V k => ⟨_, k.1.preimage c, fun a q => by rw [Set.mem_preimage, hF, k.2]⟩, fun _ _ _ _ => t.act .., t.triv,
    fun x a q => by rw [comm, t.gal], fun x a q e => t.fixed _ _ _ (by simpa only [hF, comm] using congrArg F e),
    fun γ x a q st pw u e => t.free γ x a _ st pw u (by simpa only [hF, comm] using congrArg F e)⟩

include t in
theorem inside_tube (V) (π : Submodule R (GA L N → Q → R)) : Inside (B.tube Y i U (coef S V π)) (coef S V π) := inside (Y.emb.comp (generalLinearEmbeddingMap i)) t.act V π

include t in
theorem cutoff_mem [Finite Q] (sm : Smooth S θ) {r} (good : B.IsGood X T r) (s) (ne : s ≠ []) (f) (hf : f ∈ inducedCoefficientModule Y S θ χ) :
    cutoff U s f ∈ (B.tube Y i U (inducedCoefficientModule Y S θ χ)).sub s := by
  refine B.mem_sub.2 ⟨?_, fun a q n => by rw [cutoff_apply, ite_ne_right_iff] at n; exact n.1⟩
  choose V o hV using t.clopen
  convert InducedSpace₂.mul_mem_inducedCoefficientModule sm ((lc_mem ((finite_shares good ne).isClopen_biUnion fun x _ => o x)).comp fun P : Prop => if P then (1 : R) else 0) hf using 1
  funext a q
  simp [cutoff_apply, hV]

include h

theorem gal_adelicGeneralLinearMap (b : GA K N) : adelicGeneralLinearMap (gal L σ) (adelicGeneralLinearMap i b) = adelicGeneralLinearMap i b := by
  rw [← adelicGeneralLinearMap_comp, show (gal L σ).comp i = i from RingHom.ext fun x => (h.layer.fixed.range _).1 ⟨x, rfl⟩ ⟨σ, Subgroup.mem_zpowers σ⟩]

include res

theorem isMap_tube_core : (B.tube Y i U (inducedCoefficientModule Y S θ χ)).IsMap (B.core X (inducedCoefficientModule X T θ₀ χ₀)) id id (pullFn 1 i m) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ f _ => by
      funext a q; simp only [pullFn_apply, BuildingTube.sys_ρ, id, one_mul, map_mul, map_inv, adelicGeneralLinearMap_emb h.emb.side],
    fun s _ f k => B.mem_sub.2 ⟨h.emb.pullFn_mem res.res 1 k.1, fun a q n => ((B.mem_sub.1 k).2 _ _ n).imp fun x u => by simpa using u.1⟩,
    by rintro s - _ - (rfl : _ = 0); exact Submodule.zero_mem _⟩

theorem isMap_down : (B.tube Y i U (inducedCoefficientModule Y S θ χ)).IsMap (X.sys (inducedCoefficientModule X T θ₀ χ₀) .univ) id (fun v => .plain v.g) (pullFn 1 i m) :=
  have k := isMap_tube_core (U := U) h res
  ⟨fun _ _ => plain_smul .., k.lin, k.eqv, fun s n f m => (k.sub s n f m).1, by rintro s - _ - (rfl : _ = 0); exact Submodule.zero_mem _⟩

theorem legs (x) : B.aug X _ (B.brauerOnTube X Y i U (inducedCoefficientModule Y S θ χ) (inducedCoefficientModule X T θ₀ χ₀) m x) = B.down X Y i U _ _ m x ∧
    brauerOnChains i m _ _ (B.up Y i U _ x) = B.down X Y i U _ (inducedCoefficientModule X T θ₀ χ₀) m x := by
  constructor <;> rw [← LinearMap.comp_apply] <;> refine LinearMap.congr_fun (Sys.hom_ext fun s ne f k => ?_) x <;>
    rw [LinearMap.comp_apply, (isMap_down h res).map_of k]
  · rw [(isMap_tube_core h res).map_of k, (isMap_aug _).map_of ((isMap_tube_core h res).sub s ne f k), List.map_id]; rfl
  · rw [(isMap_up _).map_of k, ← h.brauerOnChains_of res (.inr ⟨rfl, rfl⟩) _ k.1, List.map_map,
      show vertexEmbeddingMap i ∘ (fun v : B.V => .plain v.g) = fun v => .plain (generalLinearEmbeddingMap i v.g) from funext fun v => Vx.ext rfl (Set.image_empty _)]
    rfl

include t

theorem isPerm (triv : ∀ a : K, σ • a = a) {r} (good : B.IsGood X T r) {σS : Module.End R (inducedCoefficientModule Y S θ χ)} {rS : inducedCoefficientModule Y S θ χ →ₗ[R] inducedCoefficientModule X T θ₀ χ₀}
    (sp : IsSplit p σS rS) (cσ : ∀ f, (σS f).1 = galFn σ (· ∘ n.symm) f.1) (cr : ∀ f, (rS f).1 = pullFn 1 i m f.1) :
    IsPerm p (B.galTube Y i σ U (inducedCoefficientModule Y S θ χ) n) (B.brauerOnTube X Y i U _ (inducedCoefficientModule X T θ₀ χ₀) m) := by
  have := h.finite
  have inv (x a q) : U x (adelicGeneralLinearMap (gal L σ⁻¹) a) (n.symm q) ↔ U x a q := by
    rw [← t.gal, ← adelicGeneralLinearMap_comp, ← gal_mul, mul_inv_cancel, gal_one, adelicGeneralLinearMap_id, n.apply_symm_apply]
  have E (b : GA K N) : adelicGeneralLinearMap (gal L σ⁻¹) (adelicGeneralLinearMap i b) = adelicGeneralLinearMap i b := by
    conv_lhs => rw [← gal_adelicGeneralLinearMap h, ← adelicGeneralLinearMap_comp, ← gal_mul, inv_mul_cancel, gal_one, adelicGeneralLinearMap_id]
  rw [BuildingTube.galTube, show B.galoisActVertex σ = id from funext (galoisActVertex_triv triv)]
  refine (inside_tube t _ _).isPerm (inside_core _ _) ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ f _ => ?_,
    fun s _ f k => B.mem_sub.2 ⟨cσ ⟨f, k.1⟩ ▸ Subtype.prop _, fun a q z => ?_⟩, by rintro s - _ - (rfl : _ = 0); exact Submodule.zero_mem _⟩
    (isMap_tube_core h res) cσ cr sp (cutoff U) (cutoff_mem t h.smooth good) (fun _ _ => cutoff_eq) (fun s f => ?_) fun s f k => ?_
  · funext a q; simp only [galFn, Function.comp, BuildingTube.sys_ρ, id, map_mul, map_inv, ← adelicGeneralLinearMap_emb h.emb.side, E]
  · simpa only [inv, List.map_id] using (B.mem_sub.1 k).2 (adelicGeneralLinearMap (gal L σ⁻¹) a) (n.symm q) z
  · funext a q; simp only [galFn, Function.comp, cutoff_apply, inv]
  funext a q
  rw [pullFn_apply, pullFn_apply, cutoff_apply, ite_eq_left_iff, eq_comm, not_imp_comm]
  exact fun z => ((B.mem_sub.1 k).2 a q z).imp fun x u => ⟨u.1, t.fixed _ _ _ (by rw [one_mul, gal_adelicGeneralLinearMap h, (h.fixed _).1 ⟨q, rfl⟩])⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.TubeChains
