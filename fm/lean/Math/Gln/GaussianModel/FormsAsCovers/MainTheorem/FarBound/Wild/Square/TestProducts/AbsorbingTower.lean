import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Main

noncomputable section

namespace FormsAsCovers.Blur.True

section
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open Grand.Volume (Counter Monos)
open Toric (points)
variable {K F I E σ α β : Type} [Countable β] [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [Countable E] [Countable I] [Countable α] [Fintype σ] {D d : ℕ}
  {Y : Numbers E D} {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {c : Covering 𝓜 Y}

def tinyMembersFilter {A : Type} (Tiny : ℝ → A → Prop) (𝓡 : Set A) : Filter A := ⨅ δ > 0, 𝓟 {R ∈ 𝓡 | Tiny δ R}

theorem eventually_tinyMembersFilter {A : Type} {Tiny : ℝ → A → Prop} {𝓡 δ} (p : 0 < δ) : ∀ᶠ R in tinyMembersFilter Tiny 𝓡, R ∈ 𝓡 ∧ Tiny δ R :=
  mem_iInf_of_mem δ (mem_iInf_of_mem p (mem_principal_self _))

theorem Covering.Sizes.narrow_image (τ : c.Sizes) {δ R} (h : τ.Tiny δ R) : τ.Narrow δ (emb F c.G '' R) :=
  let ⟨g, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (τ.finite h).countable
  ⟨1, (0, ·) '' R, (τ.finite h).image _, by simp [image_image, subset_preimage_image], .of_forall fun _ => τ.mono g h (by
    rintro _ ⟨_, ⟨a, m, rfl⟩, rfl⟩; exact ⟨a, m, by simpa [c.u_zero] using! (e a m).symm⟩)⟩

theorem Covering.Sizes.exists_absorbing (τ : c.Sizes) (𝓡 : Set (Set F)) [Countable 𝓡] (H : Polar σ d Y) {Θ : AddChar (σ → ℚ) c.G} (scalar : ∀ t, IsScalar (Θ t)) {S : (σ → ℚ) → Set c.G}
    (eq : ∀ a, (Θ a * c.x ·) '' {φ | 0 ≤ a ∧ ∃ n, φ ∈ points (H.body n a)} = S a) {γ : α → c.G →ₒ c.G} {r : α → ℚ} (h : ∀ g, IsAuto K (γ g)) (p : ∀ g, 0 < r g)
    (keeps : ∀ g, τ.Preserves (γ g)) (perm : ∀ g a, Pos a → γ g '' S (r g • a) = S a) {N : β → I → Set c.G} (thin : ∀ b, ∀ δ > 0, ∀ᶠ i in 𝒰, τ.Narrow δ (N b i)) :
    ∃ X : Tower K c.G late σ d, X.v = H.v ∧ X.scalars = S ∧ (∀ g, X.Above (X.map (h g) (p g))) ∧ (∀ t, ∀ᶠ i in late, X.pad t i ⊆ range (Θ t * c.x ·) * range (emb F c.G)) ∧
      X.IsToric H c.x ∧ (∀ Γ ⊆ range γ, X.IsMade H c.x τ.Narrow Γ) ∧ (∀ b, X.Terms 𝒰 0 (N b)) ∧ X.Terms (tinyMembersFilter τ.Tiny 𝓡) 0 (emb F c.G '' ·) := by
  obtain ⟨J, U, B, e, base, small⟩ := exists_bases τ
  have lim {J} {l : Filter J} {N : J → Set c.G} (h : ∀ δ > 0, ∀ᶠ j in l, τ.Narrow δ (N j)) : Tendsto N l B.narrow :=
    B.tendsto_narrow.2 fun Q q ε p => let ⟨δ, z, k⟩ := small Q q ε p; (h δ z).mono fun _ => k _
  have own (δ) (z : δ > 0) : ∀ᶠ j in U, τ.Narrow δ (B.base j) :=
    (base (.id _) ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => c.mono _, fun δ z => ⟨δ, z, by simp⟩⟩ δ z).mono fun j h => image_id (B.base j) ▸ h
  have narrow := lim own
  obtain rfl : H.scalars B Θ = S := funext fun a => by rw [← eq, ← e]; rfl
  obtain ⟨all, left, right⟩ : ∃ all : β × I ⊕ 𝓡 → Set c.G, (∀ b i, all (.inl (b, i)) = N b i) ∧ ∀ R, all (.inr R) = emb F c.G '' R.1 :=
    ⟨Sum.elim N.uncurry (emb F c.G '' ·.1), fun _ _ => rfl, fun _ => rfl⟩
  let P (b : (β × I ⊕ 𝓡) × (σ → ℚ) × ℚ) (q : ℕ × J) := excess K (B.κ q.2) (Variety.tens (all b.1) (H.pad B Θ b.2.1 q)) (od '' H.pad B Θ b.2.1 q) ≤ b.2.2
  let T (b : _ ⊕ _) (q) := Sum.elim (P · q) ((H.tower narrow scalar).Test B.x q) b
  obtain ⟨X, f, pad, κ, v, scalars, above, rel⟩ := (H.tower narrow scalar).exists_sequence (fun _ => (to_countable _).image _)
    (fun g => H.above narrow scalar (h g) (p g) (perm g) (lim (base _ (keeps g)))) (R := fun (b : ℕ ⊕ _) _ q =>
      b.elim (fun m : ℕ => τ.Narrow (1 / (m + 1)) (B.base q.2)) fun b => (∀ᶠ q in Polar.after U, T b q) → T b q)
    fun b => .of_forall fun _ => by cases b; exacts [Polar.tendsto_after.eventually (own _ Nat.one_div_pos_of_nat), eventually_imp_distrib_left.2 id]
  refine ⟨X, v, scalars, above, fun t => (eventually_const.1 (rel (.inl 0))).mono fun i ⟨g, _, _, s, _⟩ => ?_,
    e ▸ (H.isToric narrow scalar).isToric_of_eventually_test (fun b k => (eventually_const.1 (rel (.inr (.inr b)))).mono fun i m => by
      obtain ⟨_ | _, S, t, Λ, w⟩ := b <;> rw [Tower.Test, pad, κ] <;> exact m k) scalars,
    fun Γ sub => ⟨Θ, J, U, B, f, scalar, e, own, small, v, scalars, pad, fun m => eventually_const.1 (rel (.inl m)),
      fun _ m => let ⟨g, e⟩ := sub m; base _ (e ▸ keeps g)⟩, ?_⟩
  · rw [pad]; dsimp only [Polar.tower, Polar.pad]; split; swap; · simp
    rintro _ ⟨_, ⟨_, ⟨φ, -, rfl⟩, y, m, rfl⟩, rfl⟩
    obtain ⟨k, -, l⟩ := s ⟨y, m, rfl⟩
    obtain rfl := inv_smul_eq_iff.2 l
    exact ⟨_, ⟨φ + k.1, rfl⟩, _, ⟨g⁻¹ • k.2, rfl⟩, by simp only [smul_mul', c.scalar, map_smul, e, c.x.map_add_eq_mul, mul_assoc]⟩
  suffices key : X.Terms (B.narrow.comap all) 0 all by
    refine ⟨fun φ t ε z q => ?_, fun t ε z q => ?_⟩ <;> replace key := eventually_comap.1 (key z q)
    · filter_upwards [(lim (thin φ)).eventually key] with i k
      simpa only [left] using k _ (left φ i)
    have tiny : ∀ δ > 0, ∀ᶠ R in tinyMembersFilter τ.Tiny 𝓡, τ.Narrow δ (emb F c.G '' R) := fun δ p => (eventually_tinyMembersFilter p).mono fun _ k => τ.narrow_image k.2
    filter_upwards [(lim tiny).eventually key, eventually_tinyMembersFilter one_pos] with R k m
    simpa only [right] using k _ (right ⟨R, m.1⟩)
  intro t ε z q
  obtain ⟨η, q, l⟩ := exists_pos_rat_lt q
  refine ((tendsto_comap (f := all)).eventually (H.eventually_keeps narrow z (Rat.cast_pos.2 q))).mono fun i k => (eventually_const.1 (rel (.inr (.inl (i, t, η))))).mono fun j m => ?_
  rw [zero_add, pad, κ]
  refine le_trans (m (Polar.eventually_after (k.mono fun n k => k.2.mono fun j k => ?_))) l.le
  simpa only [T, Sum.elim_inl, P, Polar.pad, ite_eq_left z, (scalar t).tens_right, (scalar t).odd_image_mul, (scalar t).excess_eq] using k

end

section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology Powers Powers.Vol
open Grand.Volume (Exact vol Apt Rep single Monos)
open Grand.Variety (late familyProduct tens excess Term ev od Consts Serves Adjoins)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Powers.Flow k} {J E V σ : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}
  [AddCommGroup E] [Module ℚ E] [AddCommGroup V] [Module ℚ V] [Fintype σ] {D d : ℕ}
local notation "K" => Op k.lin
variable (𝓚 : Compositum 𝓕 φ) {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) (e : 𝓢.D = D) (f : E →+ ∀ j, (𝓕 j).E)

set_option maxHeartbeats 1600000 in
theorem exists_model_absorbs (𝓡 : Set (Set (Op Ω))) [Countable 𝓡] [Algebra ℚ (Op Ω)] [Countable V] [NeZero d] [Nonempty σ] {𝔾 : Type} [Group 𝔾] [Countable 𝔾] {A : ∀ j, Set (Op (𝓕 j).F)} (count : ∀ j, (A j).Countable)
    (dim : 0 < D) (H : Polar σ d ((𝓚.numbers 𝓢 e).comap f)) (ρ : 𝔾 → Op Ω →ₒ Op Ω)
    (τ : 𝔾 →* AddMonoid.End V) (one : ∀ a, ρ 1 a = a) (mul : ∀ g h a, ρ (g * h) a = ρ g (ρ h a)) (const : ∀ g a, ρ g (Variety.emb K _ a) = Variety.emb K _ a)
    (tiny : ∀ g, ∀ δ > 0, ∃ η > 0, ∀ N, 𝓚.smallness.TinySet η N → 𝓚.smallness.TinySet δ (ρ g '' N)) {i : E →+ V} (inj : Function.Injective i)
    (units : ∀ g ψ, ∃ χ, τ g (i ψ) = i χ ∧ (𝓚.monos 𝓢).Mono (f χ) (ρ g ∘ 𝓚.unit (f ψ))) (θ : (σ → ℚ) →+ V) {S : (σ → ℚ) → Set V}
    (eq : ∀ a, (θ a + i ·) '' {ψ | 0 ≤ a ∧ ∃ n, ψ ∈ points (H.body n a)} = S a) (perm : ∀ g a, Set.MapsTo (τ g) (S a) (S a)) :
    ∃ M : Model k φ σ d (ρ ·) (τ ·), M.X.tower.v = H.v ∧ M.X.tower.IsToric H (M.x.compAddMonoidHom i) ∧
      M.X.tower.IsMade H (M.x.compAddMonoidHom i) (narrowOf 𝓚 f fun ψ => M.x (i ψ)) (.range M.acts.hom) ∧ (∀ a, M.X.tower.scalars a = M.x '' S a) ∧
      (∀ j, ∀ a ∈ A j, ∀ ε > 0, ∃ t, Pos t ∧ M.X.tower.IsRatio t ε (Variety.emb _ M.X.F (𝓚.op j a))) ∧
      (∀ ψ, M.X.tower.Terms late 0 fun n => {M.x (-i ψ) * Variety.emb _ M.X.F (𝓚.units f ψ n)}) ∧
      M.X.tower.Terms (tinyMembersFilter 𝓚.smallness.TinySet 𝓡) 0 (Variety.emb _ M.X.F '' ·) := by
  have := inj.countable
  obtain ⟨C⟩ := nonempty_cone K (Op Ω) V
  have cancel (g v) : τ g⁻¹ (τ g v) = v := DFunLike.congr_fun (map_mul_eq_one τ (inv_mul_cancel g)) v
  choose γ he hx using fun g => C.out.extend (ρ g) (ρ g⁻¹).toRingHom (τ g) (fun a => (mul ..).symm.trans (by rw [inv_mul_cancel, one])) (Function.LeftInverse.injective (cancel g))
  replace hx (g v) : γ g (C.x v) = C.x (τ g v) := hx g v
  have one' : γ 1 = .id _ := C.out.ext (fun a => by rw [he, one]; rfl) fun v => by rw [hx, map_one]; rfl
  have mul' (g h) : γ (g * h) = (γ g).comp (γ h) := C.out.ext (fun a => show _ = γ g (γ h _) by simp only [he, mul]) fun v => show _ = γ g (γ h _) by simp only [hx, map_mul]; rfl
  have fix (g a) : γ g (Variety.emb K C.G a) = Variety.emb K C.G a := by rw [← C.out.adjoins.tower, he, const]
  have auto (g) : IsAuto K (γ g) := ⟨⟨.id _, fix g⟩, (γ g⁻¹).toRingHom, .id _, fix _,
    fun s => DFunLike.congr_fun (show (γ g⁻¹).comp (γ g) = .id _ by rw [← mul', inv_mul_cancel, one']) s⟩
  obtain ⟨𝔏, lim, reads, sizes, small⟩ := exists_covering 𝓚 𝓢 e f (x := C.x.compAddMonoidHom i) (fun g _ => (C.out.scalar _).2 g) (adjoins_comp C.out.adjoins inj) dim
  have z (c : {c : ℚ // 0 < c}) : (0 : ℝ) < c.1 := Rat.cast_pos.2 c.2
  have z' (c : {c : ℚ // 0 < c}) : (0 : ℝ) < (c.1⁻¹ : ℚ) := Rat.cast_pos.2 (inv_pos.2 c.2)
  choose root re rx using fun c : {c : ℚ // 0 < c} => C.out.extend (.ofFEmb (φ.emb (c.1⁻¹ : ℚ))) (OpHom.ofFEmb (φ.emb c.1)).toRingHom (DistribSMul.toAddMonoidHom V c.1⁻¹)
    (flow_cancel (z c) (by simp [c.2.ne'])) (smul_right_injective V (inv_ne_zero c.2.ne'))
  replace rx (c v) : root c (C.x v) = C.x (c.1⁻¹ • v) := rx c v
  have auto' (c) : IsAuto K (root c) := by
    have both (c) : ∃ ψ : K →+* K, ∀ a, root c (Variety.emb K C.G a) = Variety.emb K C.G (ψ a) :=
      (exists_constHom (φ.emb_mem (z' c))).imp fun ψ e a => by rw [← C.out.adjoins.tower, re, e, C.out.adjoins.tower]
    exact ⟨both c, (root ⟨_, inv_pos.2 c.2⟩).toRingHom, (both _).imp fun _ h => ⟨h, fun s => DFunLike.congr_fun (show (root ⟨_, inv_pos.2 c.2⟩).comp (root c) = .id _ from
      C.out.ext (fun a => show root _ (root c _) = Variety.emb _ _ a by rw [re, re, flow_cancel (z' _) (by simp [c.2.ne'])])
        fun v => show root _ (root c _) = C.x v by rw [rx, rx, inv_smul_smul₀ (inv_ne_zero c.2.ne')]) s⟩⟩
  have scale {c : ℚ} (p : 0 < c) (a) : Set.MapsTo (c • ·) (S a) (S (c • a)) := by
    rw [← eq, ← eq]; rintro _ ⟨ψ, ⟨z, n, m⟩, rfl⟩
    exact ⟨c • ψ, ⟨smul_nonneg p.le z, n, by rw [H.body_smul, Volume.points_smul p]; exact Set.smul_mem_smul_set m⟩, by simp only [map_rat_smul θ, map_rat_smul i, smul_add]⟩
  have := fun j => (count j).to_subtype
  obtain ⟨X, v, scalars, above, pad, toric, made, terms, absorbs⟩ := sizes.exists_absorbing 𝓡 H (Θ := C.x.compAddMonoidHom θ) (fun _ => C.out.scalar _) (S := (C.x '' S ·)) (γ := Sum.elim γ root) (r := Sum.elim (fun _ => 1) (↑))
    (N := Sum.elim (fun ψ n => {C.x (i (-ψ)) * Variety.emb _ C.G (𝓚.units f ψ n)})
      fun (a : Σ j, A j) n => {Variety.emb _ C.G (OpHom.ofFEmb (φ.emb ((n + 1)⁻¹ : ℚ)) (𝓚.op a.1 a.2))})
    (thin := Sum.forall.2 ⟨fun ψ _ => sizes.narrow_quot ψ, fun a δ p => Nat.hyperfilter_le_atTop <| ((Variety.tendsto_inv_nat.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_tinySet_flow 𝓚 a.1 a.2 p)).mono fun n h => sizes.narrow_emb (by simpa [small] using h)⟩)
    (fun a => by rw [← eq]; exact .trans (Set.image_congr fun ψ _ => (C.x.map_add_eq_mul (θ a) (i ψ)).symm) (Set.image_image C.x ..).symm) (Sum.rec auto auto') (Sum.rec (fun _ => one_pos) (·.2))
    (Sum.forall.2 ⟨fun g => by
      choose χ a b using units g
      refine ⟨ρ g, fun ψ => -χ (-ψ), he g, fun ψ => (hx g (i ψ)).trans (congrArg C.x (show _ = i (-χ (-ψ)) by rw [map_neg, ← a]; simp)), fun ψ => ?_, small ▸ tiny g⟩
      change (𝓚.monos 𝓢).Mono (f (- -χ (-ψ))) (ρ g ∘ 𝓚.units f (-ψ))
      rw [neg_neg]; generalize -ψ = ψ
      obtain rfl | n := eq_or_ne ψ 0
      · rw [show χ 0 = 0 from inj (by simp [← a]), map_zero]; convert (𝓚.monos 𝓢).one; ext1; simp [Compositum.units]
      · simpa [Compositum.units, n] using b ψ,
    fun c => ⟨_, (c.1⁻¹ • ·), re c, fun ψ => (rx c (i ψ)).trans (congrArg C.x (map_rat_smul i ..).symm), fun ψ => by
      change (𝓚.monos 𝓢).Mono (f (-(c.1⁻¹ • ψ))) (OpHom.ofFEmb (φ.emb (c.1⁻¹ : ℚ)) ∘ 𝓚.units f (-ψ))
      rw [← smul_neg, map_rat_smul f]; generalize -ψ = ψ
      obtain rfl | n := eq_or_ne ψ 0
      · rw [map_zero, smul_zero]; convert (𝓚.monos 𝓢).one; ext1; simp [Compositum.units]
      rw [show 𝓚.units f ψ = 𝓚.unit (f ψ) from dite_eq_right n, Compositum.unit, 𝓚.flow_word (z' c)]
      exact 𝓚.mono_word 𝓢 fun j => ⟨_, ((𝓕 j).isUnits.agrees_rep (f ψ j)).flow (𝓕 j).stable (inv_pos.2 c.2), funext fun n => by simp only [Function.comp, Volume.ofMap_hom]⟩,
      small ▸ fun δ p => (exists_pos_mul_lt p (max ((c.1⁻¹ : ℚ) : ℝ) 1)).imp fun η h => ⟨h.1, fun _ k => (tinySet_flow 𝓚 (z' c) k).mono h.2.le⟩⟩⟩) <|
    Sum.forall.2 ⟨fun g a _ => by
      change γ g '' (C.x '' S ((1 : ℚ) • a)) = C.x '' S a
      rw [one_smul, Set.image_comm (hx g), (perm g a).image_subset.antisymm fun v m => ⟨_, perm g⁻¹ a m, by simpa using cancel g⁻¹ v⟩], fun c a _ => by
      change root c '' (C.x '' S (c.1 • a)) = C.x '' S a
      have := (scale (inv_pos.2 c.2) (c.1 • a)).image_subset
      rw [inv_smul_smul₀ c.2.ne'] at this
      rw [Set.image_comm (rx c), this.antisymm fun v m => ⟨_, scale c.2 a m, inv_smul_smul₀ c.2.ne' v⟩]⟩
  let M : Model k φ σ d (ρ ·) (τ ·) := {
    X := { F := C.G, field := C.field, consts := C.consts, serves := C.serves, tower := X }
    consts := C.consts'
    acts := ⟨γ, fun s => DFunLike.congr_fun one' s, fun g h s => DFunLike.congr_fun (mul' g h) s, fix, fun g _ => above (.inl g)⟩
    root := root, root_emb := re, root_x := rx, root_above := fun c => ⟨auto' c, above (.inr c)⟩
    x := C.x, cone := C.out, scalar := C.out.scalar, adjoins := C.out.adjoins, hom_emb := he, hom_x := hx
    pad := fun t => (pad t).mono fun _ h => h.trans (Set.mul_subset_mul_right (by rintro _ ⟨ψ, rfl⟩; exact ⟨_, C.x.map_add_eq_mul (θ t) (i ψ)⟩)) }
  refine ⟨M, v, toric, by unfold narrowOf; rw [← small]; exact made _ (Set.range_subset_iff.2 fun g => ⟨.inl g, rfl⟩),
    congrFun scalars, fun j a m ε p => ?_, fun ψ => by rw [← map_neg]; exact terms (.inl ψ), small ▸ absorbs⟩
  obtain ⟨n, h⟩ := (Tower.Terms.isRatio (X := M.X.tower) (t := 1) (terms (.inr ⟨j, a, m⟩)) (fun _ => one_pos) p).exists
  have q : (0 : ℚ) < n + 1 := by positivity
  replace h := h.map (t' := (n + 1 : ℚ) • real 1) fun s m => M.root_mem ⟨_, inv_pos.2 q⟩ (by rwa [inv_smul_smul₀ q.ne'])
  refine ⟨_, fun _ => ?_, (congrArg _ ((re _ _).trans (congrArg _ (flow_cancel (z' _) (by push_cast; field_simp) _)))).mp h⟩
  simp only [Pi.smul_apply, real, Rat.smul_def, Pi.one_apply]; positivity

end

open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite 𝔸
open GaussianFoundations.Laurent (Op OpHom UltraPower)
open Grand.Variety (late)
open Grand.Volume (Exact vol ofMap)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {g : GL (Fin n) 𝔸} {P Q : Val (Exponent n) → ℝ} {δ : ℝ}
open Hodge (IsTheta)
variable {φ₀ : Test (Fin n) ℝ}

set_option maxHeartbeats 1600000 in
theorem absorbs_of_volume (𝓡 : Set (Set (Op (Sht (matrices L) n)))) [Countable 𝓡] (two : 2 ≤ frank n) {𝔾 : Subgroup (GL (Fin n) 𝔸)} [Countable 𝔾] (lin : 𝔾 ≤ linearGL n)
    (det : ∀ g ∈ 𝔾, absDet g = 1) (suits : Suits 𝓖 𝔾) {𝓔 : Ground L n} (fix : ∀ g ∈ 𝔾, 𝓔.Fixes g)
    {R} (𝓢 : (𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R))
    {V : Submodule ℚ (Test (Fin n) ℝ)} [Countable V] (stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V) (origin : φ₀ ∈ thetas n) (mem : φ₀ ∈ V) (p : IsPolytope P)
    (sub : ∀ ψ ∈ points P, ψ.val ∈ V ∧ φ₀ + ψ.val ∈ thetas n) (big : 0 < Ground.volume 𝓢 (Ground.dim_eq 𝓢 suits.sees two) P) {C : ℝ}
    (bound : ∀ Q, IsPolytope Q → (∀ ψ ∈ points Q, φ₀ + ψ.val ∈ thetas n) → Ground.volume 𝓢 (Ground.dim_eq 𝓢 suits.sees two) Q ≤ C)
    {A : Set (Op (Sht (matrices L) n))} (count : A.Countable) : 
    ∃ M : HodgeModel 𝓔 𝓖 𝔾 V stable A, M.X.tower.Terms (tinyMembersFilter (𝓔.fibre 𝓖).smallness.TinySet 𝓡) 0 (Variety.emb _ M.X.F '' ·) := by
  classical
  have e := Ground.dim_eq 𝓢 suits.sees two
  have : NeZero (2 * frank n - 2) := ⟨by omega⟩
  let _ := Variety.algebraAlong ℚ (Variety.emb (Sht.Ground L n) (Op (Sht (matrices L) n)))
  let E : Submodule ℚ (Exponent n) := V.comap Exponent.incl.toAddMonoidHom.toRatLinearMap
  let i : E →+ V := .mk' (fun ψ => ⟨ψ.1.val, ψ.2⟩) fun _ _ => rfl
  have inj : Function.Injective i := fun _ _ h => Subtype.ext (Exponent.ext (congrArg Subtype.val h))
  have := inj.countable
  let f : E →+ Unit → 𝓖.factor.E := (AddMonoidHom.single (fun _ : Unit => 𝓖.factor.E) ()).comp E.subtype.toAddMonoidHom
  let S : Set E := {ψ | φ₀ + ψ.1.val ∈ thetas n}
  have vols {Q : Val E → ℝ} (q : IsPolytope Q) : vol (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f) Q = Ground.volume 𝓢 e fun G => Q (G.comp E.subtype.toAddMonoidHom) := Vol.vol_comap _ f q
  have bdd : BddAbove (vol (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f) '' {Q | IsPolytope Q ∧ points Q ⊆ S}) :=
    ⟨C, Set.forall_mem_image.2 fun Q ⟨q, l⟩ => (vols q).trans_le (bound _ (q.comp _) (by rw [Vol.points_comp q]; exact Set.forall_mem_image.2 l))⟩
  have has : Ground.volume 𝓢 e P ∈ vol (((𝓔.fibre 𝓖).numbers 𝓢 e).comap f) '' {Q | IsPolytope Q ∧ points Q ⊆ S} := by
    obtain ⟨π, inv⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
    replace inv {ψ} (m : ψ ∈ points P) : (π ψ).1 = ψ := congrArg Subtype.val (LinearMap.congr_fun inv ⟨ψ, (sub ψ m).1⟩)
    have q := p.comp π.toAddMonoidHom
    refine ⟨_, ⟨q, by rw [Vol.points_comp p]; exact Set.image_subset_iff.2 fun ψ m => show φ₀ + (π ψ).1.val ∈ thetas n from (inv m).symm ▸ (sub ψ m).2⟩,
      (vols q).trans (congrArg _ (funext fun G => ?_))⟩
    obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
    have le {G G' : Val (Exponent n)} (h : ∀ ψ ∈ points P, G ψ = G' ψ) : P G ≤ P G' := let ⟨ψ, m, e⟩ := b G; e.ge.trans ((h ψ (a ψ m)).trans_le (a ψ m G'))
    exact le_antisymm (le fun ψ m => congrArg G (inv m)) (le fun ψ m => congrArg G (inv m).symm)
  obtain ⟨H, -, body⟩ := exists_polar _ (S := S) ((convex_thetas.translate_preimage_right φ₀).linear_preimage (V.subtype ∘ₗ i.toRatLinearMap))
    (show φ₀ + 0 ∈ thetas n by rwa [add_zero]) (big.trans_le (le_csSup bdd has)) (isLUB_csSup ⟨_, has⟩ bdd)
  let τ : 𝔾 →* AddMonoid.End V := ⟨⟨fun g => AddMonoidHom.mk' (fun v => ⟨_, stable g v⟩) fun _ _ => Subtype.ext (smul_add ..),
    AddMonoidHom.ext fun v => Subtype.ext (one_smul _ v.1)⟩, fun g h => AddMonoidHom.ext fun v => Subtype.ext (mul_smul g.1 h.1 v.1)⟩
  have unit (ψ : E) : (𝓔.fibre 𝓖).unit (f ψ) = fun j => ofMap (𝓖.u ψ.1 j).rep.1 := 𝓔.word_eq _
  obtain ⟨M, -, toric, made, scalars, ratio, quot, absorbs⟩ := exists_model_absorbs (𝓔.fibre 𝓖) 𝓢 e f 𝓡 (A := fun _ => A) (fun _ => count) (by omega) H (fun g : 𝔾 => OpHom.ofFEmb (Sht.act _ g.1)) τ (fun a => Op.graph_inj.1 (by simp))
    (fun g h a => Op.graph_inj.1 (by simp [Sht.act_act _ (lin g.2) (lin h.2)])) (fun g => 𝓔.act_emb (fix g g.2)) (fun g _ => 𝓔.exists_tinySet (lin g.2) (fix g g.2) two) inj
    (fun g ψ => ⟨⟨g.1 • ψ.1, stable g (i ψ)⟩, rfl, by rw [unit]; simpa only [Volume.ofMap_hom] using! Ground.mono 𝓢 (suits.agrees g ψ.1)⟩)
    (.mk' (fun a => a () • (⟨φ₀, mem⟩ : V)) fun _ _ => add_smul ..) (S := fun a => {v | 0 ≤ a ∧ v ∈ a () • {v : V | v.1 ∈ thetas n}})
    (fun a => Set.ext fun v => ⟨by
      rintro ⟨_, ⟨z, k⟩, rfl⟩
      obtain ⟨ψ, m, rfl⟩ := (body a z _).1 k
      exact ⟨z, ⟨φ₀, mem⟩ + i ψ, m, by simp only [map_rat_smul i, smul_add, AddMonoidHom.mk'_apply]⟩, by
      rintro ⟨z, v, m, rfl⟩
      obtain ⟨ψ, rfl⟩ : ∃ ψ, ⟨φ₀, mem⟩ + i ψ = v := ⟨⟨⟨v.1 - φ₀, by simp [m.2.1, origin.2.1], by simp [MeasureTheory.integral_sub v.1.integrable φ₀.integrable, m.2.2, origin.2.2]⟩,
        V.sub_mem v.2 mem⟩, Subtype.ext (add_sub_cancel φ₀ v.1)⟩
      exact ⟨a () • ψ, ⟨z, (body a z _).2 ⟨ψ, m, rfl⟩⟩, by simp only [map_rat_smul i, smul_add, AddMonoidHom.mk'_apply]⟩⟩)
    (by
      rintro g a _ ⟨z, v, m, rfl⟩
      exact ⟨z, τ g v, show g.1 • v.1 ∈ thetas n from ⟨m.1.act g.1, by simpa using m.2.1, by rw [Test.integral_act, det g g.2, one_smul, m.2.2]⟩, (map_rat_smul (τ g) ..).symm⟩)
  replace quot {ψ} (m : ψ ∈ E) (z : ψ ≠ 0) : M.X.tower.Terms late 0 fun j => {M.x (-i ⟨ψ, m⟩) * Variety.emb _ M.X.F (ofMap (𝓖.u ψ j).rep.1)} := by
    have k := quot ⟨ψ, m⟩
    rwa [show (𝓔.fibre 𝓖).units f ⟨ψ, m⟩ = (𝓔.fibre 𝓖).unit (f ⟨ψ, m⟩) from dite_eq_right (mt (congrArg Subtype.val) z), unit] at k
  refine ⟨⟨M, ⟨E, _, inferInstance, _, H, _, toric⟩, inferInstance, fun z => (scalars _).trans (congrArg _ (Set.ext fun _ => and_iff_right fun _ => z)), fun m z => (quot m z).mk_mem,
    fun m t _ z p q => (quot m z).isRatio (t := fun _ => t) (fun _ => p) q, fun m q => by simpa [Compositum.op, Ground.fibre] using! ratio () _ m _ q,
    ⟨R, 𝓢, e, f, i, H, rfl, fun _ => rfl, made⟩, fun {v a Φ} z zero mass theta le => ?_,
    ⟨_, H, i, ⟨φ₀, mem⟩, origin, fun _ => rfl, toric, fun ψ m => (body 1 zero_le_one _).2 ⟨ψ, m, one_smul ..⟩, fun P Q p q a b l => by
      rw [vols p, vols q]; exact Ground.volume_mono 𝓢 e (p.comp _) (q.comp _) (fun _ => a _) (fun _ => b _) l⟩⟩, absorbs⟩
  have split {v : V} (a : v.1 0 = 1) (b : ∫ x, v.1 x = 1) : ∃ ψ, ⟨φ₀, mem⟩ + i ψ = v := ⟨⟨⟨v.1 - φ₀, by simp [a, origin.2.1],
    by simp [MeasureTheory.integral_sub v.1.integrable φ₀.integrable, b, origin.2.2]⟩, V.sub_mem v.2 mem⟩, Subtype.ext (add_sub_cancel φ₀ v.1)⟩
  obtain ⟨ψ, rfl⟩ := split zero mass
  have pos : Pos fun _ : Unit => a := fun _ => z
  rw [smul_add, ← map_rat_smul i, M.x.map_add_eq_mul]
  refine toric.mem (ψ := a • ψ) pos (fun k _ m => ?_) fun t q => ?_
  · obtain ⟨χ, j, rfl⟩ := (body _ pos.le _).1 ⟨k, m⟩
    exact (scalars _).ge ⟨_, ⟨pos.le, ⟨φ₀, mem⟩ + i χ, j, rfl⟩, by dsimp only; rw [smul_add, ← map_rat_smul i, M.x.map_add_eq_mul]; rfl⟩
  refine (Φ.eventually_all.2 fun φ m => show ∀ᶠ k in atTop, ∃ χ, ⟨φ₀, mem⟩ + i χ = φ ∧ a • χ ∈ points (H.body k fun _ => a) from ?_).mono fun k all => ?_
  · obtain ⟨χ, rfl⟩ := split (theta φ m).2.1 (theta φ m).2.2
    obtain ⟨j, h⟩ := (body _ pos.le _).2 ⟨χ, theta _ m, rfl⟩
    exact (eventually_ge_atTop j).mono fun k l => ⟨χ, rfl, fun G => (h G).trans (H.body_mono pos.le l G)⟩
  have poly := ((show IsPolytope (Toric.lin (a • ψ)) from isPolytope_iff.2 ⟨{a • ψ}, by simp, by simp⟩).sup (H.isPolytope pos.le k)).add (H.isPolytope q.le k)
  rw [vols poly, vols (H.isPolytope (pos.add q).le k)]
  refine Ground.volume_mono 𝓢 e (poly.comp _) ((H.isPolytope (pos.add q).le k).comp _) (fun _ => add_nonneg (le_sup_of_le_right (H.body_nonneg pos.le k _)) (H.body_nonneg q.le k _))
    (fun _ => H.body_nonneg (pos.add q).le k _) (le.mono fun c ⟨φ, m, l⟩ => ?_)
  obtain ⟨χ, rfl, h⟩ := all φ m
  rw [H.body_add]
  refine add_le_add (sup_le (le_trans ?_ (h _)) le_rfl) le_rfl
  refine (Val.map_rat ((-c.1.val).comp E.subtype.toAddMonoidHom) a ψ).trans_le ((mul_le_mul_of_nonneg_left (neg_le_neg (a := c.1.G χ.1.val) (b := c.1.G ψ.1.val) ?_) (Rat.cast_pos.2 z).le).trans
    (Val.map_rat ((-c.1.val).comp E.subtype.toAddMonoidHom) a χ).ge)
  exact le_of_add_le_add_left ((map_add c.1.G φ₀ _).ge.trans (l.trans (map_add c.1.G φ₀ _).le))

set_option maxHeartbeats 800000 in
theorem exists_hodge_absorbs (𝓡 : Set (Set (Op (Sht (matrices L) n)))) [Countable 𝓡]
    (two : 2 ≤ frank n) (𝓔 : Ground L n) {𝔾 : Subgroup (GL (Fin n) 𝔸)} [Countable 𝔾] (lin : 𝔾 ≤ linearGL n) (det : ∀ g ∈ 𝔾, absDet g = 1)
    (fix : ∀ g ∈ 𝔾, 𝓔.Fixes g) (suits : Suits 𝓖 𝔾) {T : Set (Test (Fin n) ℝ)} (count : T.Countable) {A : Set (Op (Sht (matrices L) n))} (count' : A.Countable) :
    ∃ (V : Submodule ℚ (Test (Fin n) ℝ)) (stable : _), T ⊆ V ∧ 
      ∃ M : HodgeModel 𝓔 𝓖 𝔾 V stable A, M.X.tower.Terms (tinyMembersFilter (𝓔.fibre 𝓖).smallness.TinySet 𝓡) 0 (Variety.emb _ M.X.F '' ·) := by
  classical
  obtain ⟨φ₀, theta, zero, mass, Φ, o, all, big⟩ := Blur.Volume.exists_big 𝓖
  have c := ((count.union (Φ.countable_toSet.image Exponent.val)).insert φ₀).to_subtype
  let V := Submodule.span ℚ (.range fun p : 𝔾 × ↥(insert φ₀ (T ∪ Exponent.val '' Φ)) => p.1.1 • p.2.1)
  have sub : insert φ₀ (T ∪ Exponent.val '' Φ) ⊆ V := fun φ m => Submodule.subset_span ⟨(1, ⟨φ, m⟩), one_smul _ φ⟩
  have stable (g : 𝔾) (v : V) : g.1 • v.1 ∈ V := (Submodule.span_le (p := V.comap (DistribSMul.toAddMonoidHom _ g.1).toRatLinearMap)).2
    (Set.range_subset_iff.2 fun p => Submodule.subset_span ⟨(g * p.1, p.2), mul_smul g.1 p.1.1 p.2.1⟩) v.2
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty ((𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R)) := inferInstance
  have e := Ground.dim_eq 𝓢 suits.sees two
  have le (Φ : Finset (Exponent n)) (h) : ∀ ψ ∈ Φ, ∀ G : Val _, G ψ ≤ Φ.sup' h G := fun ψ m G => Finset.le_sup' G m
  have top (Φ : Finset (Exponent n)) (h) (G : Val _) : ∃ ψ ∈ Φ, G ψ = Φ.sup' h G := (Finset.exists_mem_eq_sup' h G).imp fun _ h => ⟨h.1, h.2.symm⟩
  have poly (Φ h) := isPolytope_iff.2 ⟨Φ, le Φ h, top Φ h⟩
  have pos {Φ : Finset (Exponent n)} (o : 0 ∈ Φ) : 0 ≤ fun G : Val _ => Φ.sup' ⟨0, o⟩ G := fun G => (map_zero G).ge.trans (le Φ _ 0 o G)
  obtain ⟨Q₀, q, q0, h⟩ := Blur.Volume.finite_volume 𝓖 two zero mass
  replace q := q.add (isPolytope_cube 𝓖.edge)
  obtain ⟨C, h⟩ := h _ q (le_add_of_nonneg_right (cube_nonneg _))
  refine ⟨V, stable, fun _ m => sub (.inr (.inl m)), absorbs_of_volume 𝓡 two lin det suits fix 𝓢 stable ⟨theta, zero, mass⟩ (sub (.inl rfl)) (poly Φ ⟨0, o⟩) ?_
    (Ground.volume_pos 𝓢 e (poly ..) (pos o) big) (C := Ground.volume 𝓢 e (Q₀ + Lower.cube 𝓖.edge) * C) (fun P p l => ?_) count'⟩
  · exact (Toric.points_eq (le Φ _) (top Φ _)).trans_subset <| convexHull_min (t := {ψ : Exponent n | ψ.val ∈ V ∧ φ₀ + ψ.val ∈ thetas n})
      (fun ψ m => ⟨sub (.inr (.inr ⟨ψ, m, rfl⟩)), show φ₀ + ψ.val ∈ thetas n from ⟨all ψ m, by simp [zero, ψ.apply_zero],
      by simp [MeasureTheory.integral_add φ₀.integrable ψ.val.integrable, mass, ψ.integral_eq]⟩⟩)
      ((V.convex.inter (convex_thetas.translate_preimage_right φ₀)).linear_preimage Exponent.incl.toAddMonoidHom.toRatLinearMap)
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  obtain ⟨t, h⟩ := (h (insert 0 s) (by simp) fun ψ m x =>
    have k : Hodge.IsTheta (φ₀ + ψ.val) := (Finset.mem_insert.1 m).elim (fun e => by rwa [e, show (0 : Exponent n).val = 0 from rfl, add_zero]) fun m => (l ψ (a ψ m)).1
    ⟨k.nonneg x, k.mirror_nonneg x⟩).exists
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  have same := Ground.volume_legs 𝓢 e (a := Graph.JointVariety.two n) (fun _ _ => by simp [Graph.JointVariety.two, map_ofNat]) q t
  have q' := q.add ((isPolytope_cube ![Graph.anomalyExponent (Graph.JointVariety.two n), (Graph.anomalyExponent (Graph.JointVariety.two n)).exponentFieldMirror]).natCast_smul t)
  have wide := le_add_of_le_of_nonneg (le_add_of_nonneg_left (a := Lower.cube 𝓖.edge) q0)
    (smul_nonneg (t.cast_nonneg (α := ℝ)) (cube_nonneg ![Graph.anomalyExponent (Graph.JointVariety.two n), (Graph.anomalyExponent (Graph.JointVariety.two n)).exponentFieldMirror]))
  have z := (one_pos.trans_eq 𝓖.vol_cube.symm).trans_le (Lower.vol_mono _ (isPolytope_cube _) q' wide)
  have z' := Ground.volume_pos 𝓢 e q' ((cube_nonneg _).trans wide) z
  have below (G : Val _) : P G ≤ (insert 0 s).sup' (s.insert_nonempty 0) G := let ⟨ψ, m, e⟩ := b G; e.ge.trans (le _ _ ψ (Finset.mem_insert_of_mem m) G)
  exact le_trans (Lower.vol_mono _ (isPolytope_lift p) (isPolytope_lift (poly ..)) fun _ => below _)
    ((Ground.volume_le 𝓢 e q' (poly ..) ((cube_nonneg _).trans wide) (pos (s.mem_insert_self 0)) z).trans
      ((mul_le_mul_of_nonneg_left h (div_pos z' z).le).trans_eq (by rw [same, mul_comm C, ← mul_assoc, div_mul_cancel₀ _ z.ne'])))

end FormsAsCovers.Blur.True
