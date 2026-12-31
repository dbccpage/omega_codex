import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.PositiveDeterminant
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Module
open ArtinSoluble.Z.K (cob_map cob_mul cob_sub)
variable {p n : ℕ} [Fact p.Prime] {Γ Δ V W : Type} [Group Γ] [Group Δ] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

structure Bas (K : Set (List V)) (θ : List V → ZMod p) : Prop where
  supp : Kills K θ
  closed : cob θ = 0
  gen : ∀ c, Kills K c → cob c = 0 → ∃ m b, Kills K b ∧ ∀ s, c s = θ s * m + cob b s
  ne : ∀ b, Kills K b → cob b ≠ θ

section
variable {K : Set (List V)} {θ η : List V → ZMod p}

theorem Bas.change (h : Bas K θ) (k : Kills K η) (cl : cob η = 0) (ne : ∀ b, Kills K b → cob b ≠ η) : Bas K η := by
  obtain ⟨m, b, b1, b2⟩ := h.gen η k cl
  have : m ≠ 0 := fun z => ne b b1 (funext fun s => by simp [b2, z])
  refine ⟨k, cl, fun c k cl => ?_, ne⟩
  obtain ⟨l, a, a1, a2⟩ := h.gen c k cl
  exact ⟨l / m, fun s => a s - l / m * b s, fun s m => by simp [a1 s m, b1 s m], fun s => by rw [cob_sub, cob_mul, a2, b2]; field_simp; ring⟩

theorem IsThom.bas {θ : List W → ZMod p} (h : IsThom θ) {π : V → W} (su : Surjective π) : Bas (List.map π ⁻¹' miss {0}) fun s => θ (s.map π) := by
  refine ⟨fun _ => h.supp _, funext fun s => by simp [← cob_map, h.closed], fun _ => h.gen su, fun b k e => ?_⟩
  choose σ hσ using su
  exact h.ne (fun s => b (s.map σ)) (fun s m => k _ (by simpa [comp_def, hσ])) (funext fun s => by simp [← cob_map, e, comp_def, hσ])

variable {Φ : Sys (ZMod p) Δ V (ZMod p)} (sub : ∀ s a, a ∈ Φ.sub s) (null : ∀ s a, a ∈ Φ.null s ↔ s ∈ K ∨ a = 0) (len : ∀ s, s.length ≠ n + 1 → θ s = 0)
include len

theorem cut_mul : cut n (fun s a => a * θ s) = fun s a => a * θ s := funext₂ fun s a => ite_eq_left_iff.2 fun l => by simp [len s l]

include sub null

theorem nz_of_ne (ne : ∀ b, Kills K b → cob b ≠ θ) : IsNotCoboundary Φ n fun s a => a * θ s := fun b co e =>
  ne (b · 1) (fun s m => co.3 s 1 (sub _ _) ((null _ _).2 (.inl m))) (funext fun s => by simp [e s 1 (sub _ _), cut_mul len])

theorem Bas.tr [Subsingleton Δ] (h : Bas K θ) (v : Φ.Valid) (nil : [] ∈ K) : Tr Φ n fun s a => a * θ s := by
  have co {c : List V → ZMod p} (m : Kills K c) : Φ.IsCo fun s a => a * c s :=
    ⟨fun a => by simp [m [] nil], fun s => linOn_of_add (by simp [add_mul]),
      fun s a _ z => ((null s a).1 z).elim (fun z => by simp [m s z]) fun z => by simp [z],
      fun γ s a _ _ => by rw [Subsingleton.elim γ 1, v.list_one, v.ρ_one]⟩
  obtain ⟨z, z1, z2⟩ := (nz_iff (by rw [cut_mul len]; exact co h.supp) v).1 (nz_of_ne sub null len h.ne)
  rw [cut_mul len] at z2
  refine .of_trace ⟨co h.supp, fun s l a _ => by simp [len s l], by simp, by simp [cob_mul, h.closed], fun x cl e => by_contra fun ni => ?_,
    fun a _ => ⟨(a / Φ.desc (fun s a => a * θ s) z) • z, by simp [Sys.d_smul, z1], by simp [z2]⟩⟩ v
  obtain ⟨q, q1, q2⟩ := Submodule.exists_le_ker_of_notMem (p := LinearMap.range Φ.D) ni
  obtain ⟨m, b, b1, b2⟩ := h.gen (fun s => q (Φ.of s 1)) (fun s m => by simp [Sys.of_null ((null s 1).2 (.inl m))])
    (funext fun s => by rw [← ArtinSoluble.Z.K.map_cob, ← v.d_of (sub _ _)]; exact q2 ⟨_, rfl⟩)
  have : q = (Φ.desc fun s a => a * θ s).smulRight m + (Φ.desc fun s a => a * b s) ∘ₗ Φ.D := Sys.hom_ext fun s _ a ha => by
    have := (Φ.isCo_of.lin s).smul a 1 (sub _ _)
    rw [smul_eq_mul, mul_one] at this
    conv_lhs => rw [this, map_smul, b2]
    simp [(co h.supp).desc_of ha, (co b1).desc_d v ha, cob_mul, mul_add, mul_assoc]
  exact q1 (by simp [this, cl, e])
end

instance : Subsingleton (MonoidHom.id Γ).ker := ⟨fun a b => Subtype.ext (Eq.trans a.2 (Eq.symm b.2))⟩

theorem means_of_line {Φ : Sys (ZMod p) Γ V (ZMod p)} (v : Φ.Valid) {K : Set (List V)} (sub : ∀ s a, a ∈ Φ.sub s)
    (null : ∀ s a, a ∈ Φ.null s ↔ s ∈ K ∨ a = 0) : Φ.HasMeans p :=
  ⟨v, fun γ => isMean_of_line (v.lin γ).mk', fun s _ => by
    by_cases h : s ∈ K
    exacts [.top ⟨fun _ _ => sub _ _⟩ fun a _ => (null s a).2 (.inl h), .bot ⟨fun _ _ => sub _ _⟩ (by simp [null, h])]⟩

theorem sph_means (r : Representation ℝ Γ W) : (sphSys (ZMod p) r).HasMeans p :=
  means_of_line (K := List.map Prod.snd ⁻¹' miss {0}) (sphSys_valid r) (fun _ _ => trivial) fun _ _ => mem_linSys

variable [StableData p] [Stable p] {r : Representation ℝ Γ W} {L : Pic p Γ} {χ : Γ →* ZMod p} {θ : List (Γ × W) → ZMod p}

theorem IsLin.bas (h : IsLin p r L χ θ) {π : V → Γ × W} (su : Surjective π) : Bas (List.map (Prod.snd ∘ π) ⁻¹' miss {0}) fun s => θ (s.map π) := by
  refine ((h.thom 1).bas (Prod.snd_surjective.comp su)).change (fun s m => h.supp _ (by simpa)) (funext fun s => by simp [← cob_map, h.closed]) fun b k e => ?_
  choose σ hσ using fun w => su (1, w)
  exact (h.thom 1).ne (fun s => b (s.map σ)) (fun s m => k _ (by simpa [comp_def, hσ])) (funext fun s => by simp [← cob_map, e, comp_def, hσ])

variable (p r) in
theorem exists_lin : ∃ χ θ, IsLin p r (linTw p r) χ θ := by
  refine Classical.epsilon_spec (p := fun L => ∃ χ θ, IsLin p r L χ θ) ?_
  obtain ⟨t, ht⟩ := exists_thom W (ZMod p)
  have v := (sphSys_valid (k := ZMod p) r).res (MonoidHom.id Γ).ker.subtype Subtype.val_injective
  have nu (s a) : a ∈ (sphSys (ZMod p) r).null s ↔ s.map Prod.snd ∈ miss {0} ∨ a = 0 := mem_linSys
  obtain ⟨L, χ, c, sp, tr⟩ := exists_gammaSpaceModel_trace (q := .id Γ) surjective_id (sph_means r) (ht.isTrace Prod.snd_surjective v (fun _ _ => trivial) nu)
  obtain ⟨θ, e⟩ : ∃ θ : List (Γ × W) → ZMod p, cut (finrank ℝ W) c = fun s a => a * θ s :=
    ⟨(cut (finrank ℝ W) c · 1), funext₂ fun s a => by simpa using (tr.lin s).smul a 1 trivial⟩
  rw [Tr, e] at tr
  have len (s) (l : s.length ≠ finrank ℝ W + 1) : θ s = 0 := by simpa using tr.deg s l 1 trivial
  have su : Kills (List.map Prod.snd ⁻¹' miss {0}) θ := fun s m => by simpa using tr.1.3 s 1 trivial ((nu _ _).2 (.inl m))
  have cl : cob θ = 0 := funext fun s => by simpa using tr.closed s 1 trivial
  obtain ⟨m, b, b1, b2⟩ := ht.gen Prod.snd_surjective su cl
  have : m ≠ 0 := fun z => by
    obtain ⟨x, x1, x2⟩ := tr.surj 1 trivial
    refine (nz_iff (e ▸ tr.1) v).2 ⟨x, x1, by rw [e, x2]; simp⟩ (fun s a => a * b s) ⟨by simp [b1 [] (by simp)], fun _ => linOn_of_add (by simp [add_mul]),
      fun s a _ z => ((nu s a).1 z).elim (fun z => by simp [b1 s z]) fun z => by simp [z],
      fun γ s a _ _ => by rw [Subsingleton.elim γ 1, v.list_one, v.ρ_one]⟩ (by simp [e, b2, z, cob_mul])
  refine ⟨_, χ, θ, sp.congr fun s l a _ => (if_pos l).symm.trans (congrFun₂ e s a), len, su, cl, fun γ =>
    ⟨fun s m => su _ (by simpa [comp_def]), funext fun s => by simp [← cob_map, cl], fun s l => len _ (by simpa), fun a a1 a2 => ?_⟩⟩
  exact ht.ne (fun s => m⁻¹ * (a s - b (s.map (γ, ·)))) (fun s m => by simp [a1 s m, b1 (s.map (γ, ·)) (by simpa [comp_def])])
    (funext fun s => by rw [cob_mul, cob_sub, a2, ← cob_map]; simp [b2]; field_simp)

theorem IsLin.eq (h : IsLin p r L χ θ) : L = linTw p r := by
  obtain ⟨χ', θ', k⟩ := exists_lin p r
  have nu (s a) : a ∈ (sphSys (ZMod p) r).null s ↔ s ∈ List.map Prod.snd ⁻¹' miss {0} ∨ a = 0 := mem_linSys
  refine Sp.unique (q := .id Γ) (χ := χ) (χ' := χ') surjective_id (h.sp.cast (Pic.comap_id _).symm) ?_ (k.sp.cast (Pic.comap_id _).symm) ?_
  · exact Bas.tr (fun _ _ => trivial) nu h.len (by simpa using h.bas surjective_id) (h.sp.1.1.res _ Subtype.val_injective) (by simp)
  · exact nz_of_ne (fun _ _ => trivial) nu k.len (by simpa using (k.bas surjective_id).ne)

theorem IsLin.comap (h : IsLin p r L χ θ) (f : Δ →* Γ) : IsLin p (r.comp f) (Pic.comap f L) (χ.comp f) fun s => θ (s.map (Prod.map f id)) :=
  ⟨h.sp.pull (sph_means _) f (π := Prod.map f id) (f := id)
      ⟨by simp, fun _ _ => linOn_of_add (by simp), by simp, by simp, by simp [comp_def]⟩ .id,
    fun s l => h.len _ (by simpa), fun s m => h.supp _ (by simpa [comp_def]), funext fun s => by simp [← cob_map, h.closed],
    fun γ => by simpa [comp_def] using h.thom (f γ)⟩

theorem comap_linTw (r : Representation ℝ Γ W) (f : Δ →* Γ) : Pic.comap f (linTw p r) = linTw p (r.comp f) :=
  let ⟨_, _, h⟩ := exists_lin p r; (h.comap f).eq

variable (p r) in
theorem exists_lin_pos (pos : ∀ γ, 0 < LinearMap.det (r γ)) : ∃ θ, IsLin p r (linTw p r) 1 θ := by
  obtain ⟨χ, θ, h⟩ := exists_lin p (Units.coeHom (Module.End ℝ W))
  have k := h.comap r.toHomUnits
  rw [comap_linTw, show χ.comp r.toHomUnits = 1 from MonoidHom.ext fun γ => congrArg Units.val (char_pos χ.toHomUnits (g := r.toHomUnits γ) (pos γ))] at k
  exact ⟨_, k⟩

open Ch.PD HermitianFamily in
variable (p) in
theorem exists_lin_herm (N : ℕ) (K : Type) {G : Type} [Field K] [NumberField K] [NumberField.IsTotallyComplex K] [Group G] [MulSemiringAction G K]
    (odd : Odd (Nat.card G)) : ∃ θ, IsLin p (hfRep symSemi) (hermTw p N K G) 1 θ := exists_lin_pos p _ fun g => by
  rw [← g.inl_left_mul_inr_right, map_mul, map_mul]
  refine mul_pos ?_ (odd.pow_pos_iff.1 (by simp only [← map_pow, pow_card_eq_one', map_one, one_pos]))
  let R : InfinitePlaceGeneralLinear K N →* Module.End ℝ (HermitianFamily K N) := ⟨⟨fun g => hermitianPullback fun w => (g w)⁻¹.1, by ext : 2; simp⟩, fun _ _ => by ext : 2; simp [Matrix.mul_assoc]⟩
  have e : hfRep symSemi (.inl g.1 : Sym₁ N K G) = R (toC g.1) := LinearMap.ext fun Q => ev_ext _ _ fun x => by
    rw [ev_hfRep, ← map_inv]; exact (ev_pull _ _ Q).symm.trans (congrArg (ev · _) (one_smul G x))
  have : (SignType.sign (LinearMap.det (R (toC g.1))) : ℤ) = 1 :=
    DFunLike.congr_fun (hom_eq_one (((SignType.castHom.comp signHom).toMonoidHom.comp LinearMap.det).comp R)) _
  rw [e, ← sign_eq_one_iff]
  revert this; cases SignType.sign (LinearMap.det (R (toC g.1))) <;> simp

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
