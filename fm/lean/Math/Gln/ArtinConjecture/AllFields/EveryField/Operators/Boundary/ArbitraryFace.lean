import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.TraceCommutes
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Levi
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Kernel
import Gln.ArtinConjecture.AllFields.Chains.CrossProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)}
  {W₁ W₂ : Type} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]

private theorem exists_inverse {Γ Γ' I J A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B}
    {f : Φ.Ch →ₗ[R] Ψ.Ch} (h : IsHom 0 f) (bij : Function.Bijective f) : ∃ j : Ψ.Ch →ₗ[R] Φ.Ch, IsHom 0 j ∧ ∀ x, f (j x) = x := by
  obtain ⟨j, e⟩ : ∃ j : Ψ.Ch →ₗ[R] Φ.Ch, ∀ x, f (j x) = x := ⟨(LinearEquiv.ofBijective f bij).symm, (LinearEquiv.ofBijective f bij).apply_symm_apply⟩
  refine ⟨j, ⟨fun n x m => ?_, fun x => bij.1 (by rw [← h.comm, e, e])⟩, e⟩
  let u : ℤ → R := fun i => if i = n then 1 else 0
  have k (y) : Φ.scale u y ∈ DifferentialGrading.X n ∧ f (Φ.scale u y) = Ψ.scale u (f y) := by
    induction y using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a.2, b.2, add_mem a.1 b.1, and_self]
    | of s a _ =>
      have m : Φ.of s a ∈ DifferentialGrading.X (s.length - 1) := Sys.of_mem (by simp)
      rw [Sys.scale_apply u m, Sys.scale_apply u (h.deg m), add_zero]
      dsimp only [u]; split_ifs with l
      · simpa [l] using m
      · simp
  rw [add_zero, ← bij.1 (a₂ := j x) ((k (j x)).2.trans (by simp [e, Sys.scale_apply _ m, u]))]
  exact (k _).1

private theorem ladder {B E M L T : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup M] [AddCommGroup L] [AddCommGroup T] [Module R B] [Module R E]
    [Module R M] [Module R L] [Module R T] [DifferentialGrading B] [DifferentialGrading E] [DifferentialGrading M] [DifferentialGrading L] [DifferentialGrading T] {e : ℤ} {u : R} {i : E →ₗ[R] B} {f : B →ₗ[R] T} {f₁ : E →ₗ[R] M}
    {f₂ : M →ₗ[R] L} {f₃ : L →ₗ[R] T} {zB : B →ₗ[R] B} {zE : E →ₗ[R] E} {zM zM' : M →ₗ[R] M} {zL : L →ₗ[R] L} {zT : T →ₗ[R] T}
    (h₁ : IsHom e f₁) (h₂ : IsHom 0 f₂) (h₃ : IsHom 0 f₃) (dg : IsDifferentialGraded R T) (inv : ∃ j : B →ₗ[R] E, IsHom 0 j ∧ ∀ x, i (j x) = x)
    (e₁ : f ∘ₗ i = f₃ ∘ₗ f₂ ∘ₗ f₁) (e₂ : zB ∘ₗ i = i ∘ₗ zE) (k₁ : Htpy R e (f₁ ∘ zE) (zM ∘ f₁)) (k : Htpy R 0 zM zM')
    (k₂ : Htpy R 0 (f₂ ∘ zM') (⇑(u • zL) ∘ f₂)) (k₃ : Htpy R 0 (f₃ ∘ zL) (zT ∘ f₃)) : Htpy R e (f ∘ zB) (⇑(u • zT) ∘ f) := by
  have a := ((k.left h₂).trans k₂).left h₃
  have c := (k₃.smul dg u).right h₂
  simp only [Function.comp_def, LinearMap.smul_apply, map_smul] at a c
  have t := (((k₁.left h₂).left h₃).cast (by simp)).trans ((a.trans c).right h₁)
  obtain ⟨j, hj, e⟩ := inv
  refine ((t.right hj).cast (by simp)).congr fun x => ?_
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at e₁ e₂
  simp only [Function.comp_apply, ← e₁, ← e₂, e, LinearMap.smul_apply]

open Md in
theorem Md.cochain_of_exact {c c' : Ker (n + n') (n + n') K R} (hc : (parSite n n' X S' b χ).IsCochain c) (ex : (parSite n n' X S' b χ).IsExact (c - c')) (nil : c' [] = 0) :
    (parSite n n' X S' b χ).IsCochain c' := by
  obtain ⟨k, hk, e⟩ := ex
  replace e (s U) (a : (parSite n n' X S' b χ).allowed s) (t : Kron.IsTest (invOn _ S') U) : c' s U = c s U - cob (k · U) s := by simp [← e s U a t]
  have al {s t} (a : (parSite n n' X S' b χ).allowed s) (le : t ⊆ s) : (parSite n n' X S' b χ).allowed t := fun v m => a v (le m)
  refine ⟨nil, fun s a => ((hc.dist s a).sub (.cob fun t le => hk.dist t (al a le))).congr fun U => e s U a, fun s U a t d => ?_, fun g m s U a t => ?_⟩
  · rw [e s U a t, hc.supp s U a t d, sub_eq_zero, ← ArtinSoluble.Z.K.cob_zero (s := s)]
    exact ArtinSoluble.Z.K.cob_congr fun u le _ => (hk.supp u U (al a le) t 
      (Set.disjoint_left.2 fun y u hy => Set.disjoint_left.1 d u fun F sh => hy F fun v m => sh v (le m))).symm
  · rw [e s U a t, e, mul_sub, hc.sym g m s U a t, ArtinSoluble.Z.K.cob_map, sub_right_inj]
    · exact (ArtinSoluble.Z.K.map_cob (AddMonoidHom.mulLeft g.2.2) ..).trans (ArtinSoluble.Z.K.cob_congr fun u le _ => hk.sym g m u U (al a le) t)
    all_goals obtain ⟨γ, m, rfl⟩ := m
    exacts [shares_mv ⟨_, m.1⟩ ⟨_, m.2⟩ a, t.image (Tr.mvHomeo X γ) (mapsTo_dom X S' _)]

variable (X S' b) in
def IsBdry (𝒮 : Submodule R (LA n n' K → W)) (u : ℤ_[p]ˣ) {Ψ : OrdinaryCoefficientSystem (n + n') K R W} {Ψ₁ : OrdinaryCoefficientSystem n K R W₁} {Ψ₂ : OrdinaryCoefficientSystem n' K R W₂} (G : Ψ.Ch →ₗ[R] Ψ₁.Ch ⊗[R] Ψ₂.Ch) : Prop :=
  ∀ (χ : Kˣ →* R) (c : ∀ N, [NeZero N] → Ker N N K R) κ ω, (∀ N [NeZero N], (zetaSite N X S' χ).IsCocycle (dimX K N) (c N)) → HasFace X S' b χ n n' κ c → IsCentral X 𝒮 κ ω →
    ∀ (ι : Type) [Fintype ι] (la : (Af K)ˣ → R) (la₁ la₂ : ι → (Af K)ˣ → R), IsTwFn S' χ la → (∀ i, IsTwFn S' χ (la₁ i) ∧ IsTwFn S' χ (la₂ i)) →
    (∀ x y, (integ κ fun z => ω z * ((eps p .univ R (x / z.1 ^ n)⁻¹ : R) ^ n' * la (x / z.1 ^ n * (y / z.2 ^ n')))) = ∑ i, la₁ i x * la₂ i y) →
    Htpy R (-(deg K * (n * n') : ℕ)) (G ∘ X.zeta S' (c _) la _)
      (⇑(algebraMap _ R u.val • ∑ i, TensorProduct.map (X.zeta S' (c n) (la₁ i) Ψ₁) (X.zeta S' (c n') (la₂ i) Ψ₂)) ∘ G)

private theorem of_htpy {B T ι : Type} [Fintype ι] [AddCommGroup B] [AddCommGroup T] [Module R B] [Module R T] [DifferentialGrading B] [DifferentialGrading T] {e : ℤ} {u : R} {f g : B →ₗ[R] T}
    {zB : B →ₗ[R] B} {z : ι → T →ₗ[R] T} (dg : IsDifferentialGraded R T) (hB : IsHom 0 zB) (hz : ∀ i, IsHom 0 (z i)) (h : Htpy R e f g)
    (k : Htpy R e (g ∘ zB) (⇑(u • ∑ i, z i) ∘ g)) : Htpy R e (f ∘ zB) (⇑(u • ∑ i, z i) ∘ f) :=
  have hT : IsHom 0 ⇑(u • ∑ i, z i) := ⟨fun _ x m => by simpa using dg.smul_mem u (sum_mem (t := .univ) fun i _ => (hz i).deg m), by simp [dg.d_smul, (hz _).comm]⟩
  (((h.right hB).cast (by simp)).trans k).trans ((h.symm.left hT).cast (by simp))

variable (n n' X b) in
theorem join : ∃ u : ℤ_[p]ˣ, ∀ (R W₁ W₂ : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] S S' (H : Hyp n n' R X S b)
    (μ : W₁ →ₗ[R] W₂ →ₗ[R] H.W) π₁ π₂ (Ψ₂ : OrdinaryCoefficientSystem n' K R W₂), Ψ₂ = X.sys (coef S (cong p K n') π₂) ∅ → H.Ok S' → IsProd p S H.σ μ π₁ π₂ →
    ∀ F F' : (lev X (lcoef p S H.σ) H.A).Ch →ₗ[R] (X.sys (coef S (cong p K n) π₁) H.A).Ch ⊗[R] Ψ₂.Ch, IsHom 0 F → Htpy R 0 F' F →
    (∀ r, ∀ f ∈ coef S (cong p K n) π₁, ∀ g ∈ coef S (cong p K n') π₂, F (Sys.of _ r (Sh.Face.box μ f g)) =
      ∑ k ∈ Finset.range r.length, Sys.of _ ((r.take (k + 1)).map Prod.fst) f ⊗ₜ Sys.of _ ((r.drop k).map Prod.snd) g) →
    ∀ G : H.edge.Ch →ₗ[R] (X.sys (coef S (cong p K n) π₁) H.A).Ch ⊗[R] Ψ₂.Ch, (∀ s, Shares s (endSub n n' K b) → ∀ f ∈ (FaceEndSystem H).sub s,
      (∀ t, Two.endCapSingle (H.tr b t) f ∈ lcoef p S H.σ) →
      G (Sys.of _ s f) = F' (cup (deg K * (n * n')) (fun t => Sys.of _ (t.map (leviVertex b))) (fun t => Two.endCapSingle (H.tr b t)) s f)) →
    IsBdry X b S' (lcoef p S H.σ) u G := by
  obtain ⟨f, hf, kun⟩ := kunneth n n' X
  obtain ⟨t, ht, ker⟩ := exists_radTrace n n' X b
  obtain ⟨u, cnt⟩ := htpy_count X b hf ht
  use u
  rintro R W₁ W₂ _ _ _ _ _ _ S S' H μ π₁ π₂ _ rfl h pr F F' hF hF' aw G hG χ c κ ω hc face ce ι _ la la₁ la₂ hl hl' sum
  obtain ⟨T, hT, ex⟩ := ker R S' χ κ c h.lev h.nil hc face
  have Z (N) [NeZero N] {la} (hl : IsTwFn S' χ la) : IsZeta X S' χ (c N) la := ⟨h.lev, h.nil, hc N, hl⟩
  have hom (N) [NeZero N] {W : Type} [AddCommGroup W] [Module R W] (π : Submodule R (GA K N → W)) {A la} (hA : X.IsSupp S A) (hl : IsTwFn S' χ la) :
      IsHom 0 (X.zeta S' (c N) la (X.sys (coef S (cong p K N) π) A)) :=
    (Z N hl).toZ'.isHom (by rw [BorelIwasawa.coef_enlarge h.le (isLv_congruence_group (p := p))]; exact .sys _ _ (h.isSupp hA))
  have cen : KernelFaceDefs.IsCen p κ := let ⟨Z, a, b, c, ι, m, x, y, z, e, _⟩ := ce; ⟨Z, a, b, c, ι, m, x, y, z, e⟩
  have P := h.isPar_end
  have Q := h.toOk.isPar_mid (σ := H.σ) b h.supp₁ h.fibres
  have C := Two.isCocycle h h.trace
  have M := h.toOk.isMap (σ := H.σ) b
  have h₁ : IsHom _ (toMid b H S') := C.isHom P.valid Q.valid
  have h₂ : IsHom 0 (toLev X S' b (lcoef p S H.σ) H.A) := M.isHom Q.valid Md.valid_lev
  obtain ⟨-, I, bij⟩ := h.shapiro
  obtain ⟨j, hj, e⟩ := exists_inverse (I.isHom P.valid X.valid_rel) bij
  have fac : G ∘ₗ Zeta.inc (FaceEndSystem H) _ = F' ∘ₗ toLev X S' b _ _ ∘ₗ toMid b H S' := Sys.hom_ext fun s _ f m => by
    obtain rfl | ⟨sh, m'⟩ := P.mem_sub.1 m
    · simp only [Sys.of_zero, map_zero]
    have d := Two.red_dist (R := R) h.trace
    simp only [LinearMap.comp_apply, toLev, toMid]
    rw [I.map_of m, List.map_id, id, hG s sh f m fun _ => Two.endCapSingle_mem h m' (d _), C.1.cap_of P.valid Q.valid m, cup]
    obtain z | ⟨ne, l⟩ := CapAux.faces (deg K * (n * n')) s
    · simp only [z, List.map_nil, Sys.of_nil, map_zero]
    rw [M.map_of (C.1.mem_take Q.valid m ne (List.Subset.refl _) l), List.map_id, Two.count_mcap_eq_endCapSingle h m' (d _)]
  obtain ⟨τ₀, τ, two⟩ := h.exists_two b χ
  have pc := Md.par_cocycle (b := b) (hc (n + n'))
  refine of_htpy (g := F ∘ₗ toLev X S' b _ _ ∘ₗ toMid b H S' ∘ₗ j) (X.valid_sys.isDifferentialGraded₂.tensor X.valid_sys.isDifferentialGraded₂) ((Z _ hl).toZ'.isHom ?_) (fun i => ?_) ?_ ?_
  · rw [Hyp.edge, BorelIwasawa.coef_enlarge h.le (isLv_congruence_group (p := p))]; exact .rel _ _ _ (h.isSupp h.supp₀) (h.isSupp h.supp₁)
  · exact Cross.isHom_map (e := 0) (e' := 0) X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (hom n π₁ h.supp (hl' i).1)
      (hom n' π₂ (fun _ => False.elim) (hl' i).2) .zero
  · rw [show G = F' ∘ₗ toLev X S' b _ _ ∘ₗ toMid b H S' ∘ₗ j from LinearMap.ext fun x => (congrArg G (e x)).symm.trans congr($fac (j x))]
    exact (hF'.right (f := _ ∘ₗ _ ∘ₗ _) (h₂.comp (h₁.comp hj))).cast (by simp)
  refine ladder h₁ h₂ hF (X.valid_sys.isDifferentialGraded₂.tensor X.valid_sys.isDifferentialGraded₂) ⟨j, hj, e⟩ (LinearMap.ext fun x => ?_) (h.zeta_eq (Z _ hl))
    (TraceCommutes.commute two h.lev.finite (hc _) hl (Md.isFund_par n n' X b).1 (P.isPull hl) (Q.isPull hl) (P.isCocycle pc) (Q.isCocycle pc)) (Q.htpy hl pc.1 ex)
    (cnt R H.W H.σ S S' H.A χ T _ la h.toOk hT (isLKer h.lev h.nil cen (hc n) (hc n')) hl (Md.cochain_of_exact pc.1 ex ?_) _ Q)
    (kun R H.W W₁ W₂ H.σ μ π₁ π₂ S S' H.A h.toOk pr F hF aw χ _ _ κ ω (hc n) (hc n') ce ι la la₁ la₂ hl hl' sum)
  · simp only [LinearMap.comp_apply, bij.1 (e (Sys.map _ _ id id x))]
  · funext U
    unfold inflKer cup alongRad
    simp only [List.drop_nil, List.map_nil, hT.deg [] (by simp)]
    exact Md.integ_zero' X.odd h.nil _

end ArtinAllFields.EF.Op.Bd
