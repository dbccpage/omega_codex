import Gln.GaussianModel.Arakelov.Digits.Cubes
import Gln.GaussianModel.Arakelov.Digits.PositiveBundle

noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Topology Matrix RamanujanBound RamanujanBound.Variety
variable {k I σ : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {n : I → ℕ+} {b : X.G}

variable (S) in
abbrev full (t : ℕ) (a : X.G) := S.omega (V := Unit) t a ⊤

theorem mem_sec_full {t a v} (p : S.Big t a) (q : S.Big t b) :
    v ∈ sec (S.full t a) b ↔ ∃ f, (f ∈ (X.prod X).deg (a, b) ∧ f ∈ diagonal X ^ t) ∧ S.F.coords a f ∘ Prod.snd = v := by
  rw [mem_sec_omega (S.F.form a ∘ₗ S.F.coord a) (fun _ => mem_sec.2 ⟨fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (S.F.vec_mem ..), by simp⟩)
    (fun _ m => S.F.form_coord _ (mem_sec.1 m).1) p q]
  exact ⟨fun ⟨f, m, e⟩ => ⟨f (), (mem_both.1 m).1 (), funext e⟩,
    fun ⟨f, m, e⟩ => ⟨fun _ => f, mem_both.2 ⟨fun _ => m, fun φ => mem_sec.2 ⟨fun _ => second_deg m.1 φ, by simp⟩⟩, congrFun e⟩⟩

variable {t δ : I → ℕ} {a g v w c : I → X.G} (ht : Short (n ·) t) (ha : ShortDeg (n ·) a)
include ht ha

section
variable (big : ∀ i, S.Big (t i) (a i))
include big

theorem onto_full : Onto n (fun _ => 1) (fun i => S.𝒜.const (S.lin (V := Unit) (a i) ⊤)) (fun i => S.near (V := Unit) (t i) (a i) ⊥) fun i => S.near (t i) (a i) ⊤ :=
  onto_const (V := fun _ => Unit) ht ha ha big .one (by simp [mem_sec, X.one_mem]) .top fun _ _ _ y h _ => ⟨y, h, by simp⟩

theorem bundle_full : IsBundle n fun i => S.full (t i) (a i) :=
  have := S.F.cardHasFewDigits_of_shortDeg ha
  bundle_omega (onto_full ht ha big) (bundle_const ha (Framed.top.retract _ _ (S.F.tidy_form ha) (S.F.tidy_coord ha)
    (fun _ _ _ => mem_sec.2 ⟨fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (S.F.vec_mem ..), by simp⟩) fun _ _ m => ⟨trivial, S.F.form_coord _ (mem_sec.1 m).1⟩))
    (bundle_near ht ha big .bot)

theorem eventually_full {α v} (hv : Digits₁ (n ·) v) (mem : ∀ i, v i ∈ S.full (t i) (a i) α) (hg : ShortDeg (n ·) g) (big' : ∀ i, S.Big (t i) (g i)) :
    ∀ᶠ N : ℕ in atTop, ∃ f, InPower (n ·) (diagonal X) (fun i => (a i, g i + (N * n i) • (S.𝒜.s α).deg)) t f ∧
      ∀ i, S.π α ∘ S.F.coords _ (f i) ∘ Prod.snd = S.π α (S.𝒜.s α).val ^ (N * n i) • v i := by
  classical
  have := S.F.cardHasFewDigits_of_shortDeg ha
  obtain ⟨c, f, maps, split, range⟩ := ((bundle_full ht ha big).eventually_range hg).exists
  obtain ⟨s, tidy, inv⟩ := split α
  refine ((S.𝒜.chart α).eventually_lift_pow (n := fun i : Σ _, _ => n i.1) (digits₁_iff.1 (tidy (fun i => i) hv)) (.smul .refl (-(c • S.x.deg)))).mono fun N ⟨y, hy, p⟩ => ?_
  choose z m eq using fun i => (mem_sec_full (v := (y ⟨i, ·⟩) ᵥ* f i) (b := g i + (N * n i) • (S.𝒜.s α).deg) (big i)
    ((big' i).mono le_rfl le_rfl (by rw [add_sub_cancel_left, map_nsmul]; exact nsmul_nonneg (S.𝒜.pos α) _))).1
    (mem_sec.2 ⟨fun w => by convert (maps.2 i).vecMul (v := (y ⟨i, ·⟩)) (g := (n i : ℕ) • -(c • S.x.deg) + (N * n i) • (S.𝒜.s α).deg) (fun q => (p ⟨i, q⟩).1) w using 2; module, fun β => range i ▸ ⟨_, (Chart.vecMul ..).symm⟩⟩)
  refine ⟨z, ⟨(S.F.gather_digits ha (v := fun i => S.F.coords _ (z i)) (.of fun φ q => ((Digits₁.vecMul (f := fun i q => y ⟨i, q⟩) (digits₁_iff.2 hy) maps.1).seq φ
    fun j => ((), q j)).congr fun j => (congrFun (eq _) _).symm)).congr fun i => S.F.gather_coords (m i).1, m⟩, fun i => ?_⟩
  obtain ⟨u, q⟩ := (congrFun (range i) α).ge (mem i)
  rw [eq, Chart.vecMul, show S.π α ∘ (y ⟨i, ·⟩) = S.π α (S.𝒜.s α).val ^ (N * n i) • s i (v i) from funext fun q => (p ⟨i, q⟩).2, smul_vecMul]
  exact congrArg _ (q ▸ inv i u)
end

theorem count_power [Fintype σ] [LinearOrder σ] {y : σ → I → (X.prod X).A} (hy : ∀ j, InPower (n ·) (diagonal X) (fun i => (v i, w i)) δ (y j)) (hδ : Short (n ·) δ)
    (hv : ShortDeg (n ·) v) (hw : ShortDeg (n ·) w) (hg : ShortDeg (n ·) g) (hc : ∀ q : ℕ, Twist n b fun i => c i + q • w i)
    (big : ∀ (q : ℕ) i, S.Big (t i + q * δ i) (a i + q • v i) ∧ S.Big (t i + q * δ i) (g i + q • w i))
    (exact : ∀ {J : Type} (φ : J → I) (s : J → X.G) (f : J → Finset σ → (X.prod X).A), ShortDeg (n <| φ ·) s → (∀ i, 0 ≤ e.degree (s i)) →
      let P (f : J → Finset σ → (X.prod X).A) := ∀ T, InPower (n <| φ ·) (diagonal X) (fun i => (a (φ i) + #T • v (φ i), g (φ i) + #T • w (φ i) + s i))
        (fun i => t (φ i) + #T * δ (φ i)) (f · T)
      P f → (∀ i, Koszul.d (y · (φ i)) (f i) = 0) → ∃ z, P z ∧ ∀ i, Koszul.d (y · (φ i)) (z i) = f i) :
    ∀ᶠ ν in S.counts b, ∀ p, Path ν.l n p → ∑ T : Finset σ, (-1) ^ #T * ν.at d p (fun i => S.full (t i + #T * δ i) (a i + #T • v i)) (fun i => c i + #T • w i) = 0 := by
  have st (q : ℕ) := ht.add (hδ.mul q)
  have sa (q : ℕ) : ShortDeg (n ·) fun i => a i + q • v i := ha.add (hv.map (nsmulAddMonoidHom q))
  have := fun q => S.F.cardHasFewDigits_of_shortDeg (sa q)
  let K (q : ℕ) (i) := S.full (t i + q * δ i) (a i + q • v i)
  let m (q : ℕ) (j i) : Matrix (Unit × _) (Unit × _) X.A := (S.F.push (a i + q • v i) (a i + (q + 1) • v i) (y j i)).submatrix Prod.snd Prod.snd
  let Φ (α) (q : ℕ) (i) : (X.prod X).A →+ Unit × _ → S.R α := .mk' (fun f => S.π α ∘ S.F.coords (a i + q • v i) f ∘ Prod.snd) fun _ _ => by ext; simp [Frame.coords]
  have mul {α q i f g} (j) (h : f ∈ (X.prod X).deg (a i + (q : ℕ) • v i, g)) : S.𝒜.lin α (m q j i) (Φ α q i f) = Φ α (q + 1) i (y j i * f) := by
    conv_rhs => rw [← S.F.gather_coords h]
    ext p
    simp only [Φ, AddMonoidHom.mk'_apply, vecMulLinear_apply, ← Chart.vecMul, Function.comp_apply, Frame.gather_eq, mul_sum]
    exact congrArg _ ((Fintype.sum_prod_type_right _).trans (.trans (sum_congr rfl fun z _ => by
      rw [← mul_assoc, eval_right, mul_comm (y j i), Fintype.sum_unique, mul_comm]; rfl) (map_sum ..).symm))
  have mem {α q i f s} (pos : 0 ≤ e.degree s) (h : f ∈ (X.prod X).deg (a i + (q : ℕ) • v i, g i + q • w i + s) ∧ f ∈ diagonal X ^ (t i + q * δ i)) : Φ α q i f ∈ K q i α :=
    (mem_sec.1 ((mem_sec_full (big q i).1 ((big q i).2.mono le_rfl le_rfl (by rwa [add_sub_cancel_left]))).2 ⟨f, h, rfl⟩)).2 α
  have pos (α) (N : ℕ) : 0 ≤ e.degree (N • (S.𝒜.s α).deg) := map_nsmul e.degree .. ▸ nsmul_nonneg (S.𝒜.pos α) _
  have lift {J : Type} (φ : J → I) (q) {α v} (hv mem) := eventually_full (n := (n <| φ ·)) (α := α) (v := v) ((st q).comp φ) ((sa q).comp φ) (fun _ => (big q _).1) hv mem
    ((hg.add (hw.map (nsmulAddMonoidHom q))).comp φ) fun _ => (big q _).2
  have diff {α q i} {f : Finset σ → _} {x : _ × _ → _} (h : ∀ T, #T = q → (x ⟨T, ·⟩) = Φ α q i (f T) ∧ ∃ g, f T ∈ (X.prod X).deg (a i + q • v i, g)) {T : Finset σ} (e : #T = q + 1) :
      (S.𝒜.lin α (cube (m q · i)) x ⟨T, ·⟩) = Φ α (q + 1) i (Koszul.d (y · i) f T) := by
    rw [lin_cube, Koszul.d_apply, map_sum]
    exact sum_congr rfl fun j z => have ⟨p, _, r⟩ := h (T.erase j) (by simp [z, e]); by rw [p, mul j r, map_zsmul]; rfl
  have key (q α) {J : Type} (φ : J → I) (x) (hx : Digits₁ (n <| φ ·) x) (h : ∀ i, x i ∈ (total (fun _ => K q (φ i)) {T | #T = q} ⊓ S.𝒜.ker (cube (m q · (φ i)))) α) :
      ∃ (r : J → S.R α) (s : J → X.G) (z : J → Finset σ → _), Digits (n <| φ ·) r ∧ (∀ i, 0 ≤ e.degree (s i)) ∧
        (∀ T, InPower (n <| φ ·) (diagonal X) (fun i => (a (φ i) + #T • v (φ i), g (φ i) + #T • w (φ i) + s i))
        (fun i => t (φ i) + #T * δ (φ i)) (z · T)) ∧ ∀ i T, #T = q → r i • Φ α q _ (Koszul.d (y · (φ i)) (z i) T) = (x i ⟨T, ·⟩) := by
    obtain ⟨N, cancel, H⟩ := ((S.𝒜.chart α).exists_pow.and (eventually_all.2 fun T => lift φ q (.of fun _ _ => hx.seq ..) fun i => (mem_total.1 (h i).1 T).1)).exists
    choose f hf eq using H
    let F (i T) := if #T = q then f T i else 0
    have hF (T) : InPower (n <| φ ·) (diagonal X) (fun i => (a (φ i) + #T • v (φ i), g (φ i) + #T • w (φ i) + (N * n (φ i)) • (S.𝒜.s α).deg))
        (fun i => t (φ i) + #T * δ (φ i)) (F · T) := by by_cases c : #T = q <;> simp only [F, c, ite_true, ite_false]; exacts [hf T, ⟨.const 0, by simp⟩]
    have scal (q i r f) : Φ α q i (right r * f) = S.π α r • Φ α q i f := by ext; simp [Φ, Frame.coords, mul_comm (right r), mul_comm (S.π α r)]
    have sdeg (i) := right_deg (X.pow_mem (S.𝒜.s α).mem (N * n (φ i)))
    obtain ⟨z, hz, sol⟩ := exact φ _ (fun i => right ((S.𝒜.s α).val ^ (N * n (φ i))) • F i) (.smul (.times (N + N)) _) (fun _ => pos α _)
      (fun T => ⟨((Digits.power _ (.times N)).map _).mul (hF T).1, fun i => ((hF T).2 i).imp (mul_deg (sdeg i) ·) (Ideal.mul_mem_left _ _)⟩) fun i => funext fun T => by
        rw [map_smul]
        obtain c | c := ne_or_eq #T (q + 1)
        · exact mul_eq_zero_of_right _ (sum_eq_zero fun j z => by simp [F, show #(T.erase j) ≠ q by have := card_erase_add_one z; omega])
        have deg : Koszul.d (y · (φ i)) (F i) T ∈ (X.prod X).deg (a (φ i) + (q + 1) • v (φ i), g (φ i) + (q + 1) • w (φ i) + (N * n (φ i)) • (S.𝒜.s α).deg) :=
          sum_mem fun j z => zsmul_mem (by rw [← c, ← card_erase_add_one z]; exact mul_deg ((hy j).2 _).1 ((hF _).2 i).1) _
        have := diff (f := F i) (x := S.π α (S.𝒜.s α).val ^ (N * n (φ i)) • x i) (fun T c => by simpa only [F, c, ite_true] using! ⟨(eq T i).symm, _, ((hf T).2 i).1⟩) c
        rw [map_smul, show S.𝒜.lin α _ (x i) = 0 from (h i).2, smul_zero] at this
        rw [Pi.smul_apply, ← S.F.gather_coords deg, Frame.gather_eq, smul_sum]
        refine sum_eq_zero fun p _ => ?_
        rw [smul_eq_mul, mul_left_comm, ← map_mul, ← pow_sub_mul_pow _ (Nat.le_mul_of_pos_right N (n _).pos), mul_assoc, cancel _ _ (S.F.coords_deg deg p) (congrFun this ((), p)).symm]
        simp
    obtain ⟨r, hr, inv⟩ := (Units.power (u := (n <| φ ·)) (S.𝒜.chart α).unit (.times (N + N))).inv
    refine ⟨r, _, z, hr, fun _ => pos α _, hz, fun i T c => ?_⟩
    rw [sol, Pi.smul_apply, smul_eq_mul, scal, show Φ α q _ (F i T) = _ from (congrArg _ (ite_eq_left c)).trans (eq T i), smul_smul, smul_smul, mul_assoc, map_pow, ← pow_add,
      ← add_mul, inv, one_smul]
  refine (count_cube (K := fun q _ => K q) (m := m) (fun q _ => bundle_full (st q) (sa q) (big q · |>.1)) hc
    (fun q j => ⟨.of fun φ _ _ => S.F.push_digits _ _ ((sa _).comp φ) ((sa _).comp φ) ((hy j).1.comp φ),
      fun i p _ => S.F.coords_deg (mul_deg (left_deg (S.F.vec_mem _ p.2)) ((hy j).2 i).1 rfl) _⟩) (fun q i _ j _ α x h => ?_) (fun q i => cube_cube fun j l => ?_)
    (fun i α x h z => funext fun ⟨T, p⟩ => ?_) fun q α J φ x hx h => ?_).mono fun ν h p path => h d p path fun q => have := path.small (S := S) (sa q); inferInstance
  · obtain ⟨N, f, hf, eq⟩ := (lift (fun _ : Unit => i) q (DigitsOn.finite (Set.finite_range x)) fun _ => h).exists
    rw [← Submodule.smul_mem_iff_of_isUnit _ ((S.𝒜.chart α).unit.pow (N * n i)), ← eq ()]
    exact (congrArg (· ∈ _) (mul j (hf.2 ()).1)).mpr (mem (pos α (N * n i)) ⟨mul_deg ((hy j).2 i).1 (hf.2 ()).1 (by module) (by rw [nsmulAddMonoidHom_apply]; module),
      by convert Ideal.mul_mem_mul ((hy j).2 i).2 (hf.2 ()).2 using 1; ring⟩)
  · have := fun j l => S.F.push_mul (a := a i + q • v i) (b := a i + (q + 1) • v i) (c := a i + (q + 1 + 1) • v i) (e := w i) (f := y j i)
      (by convert ((hy j).2 i).1 using 3; module) (y l i)
    ext p r; simpa [m, mul_apply, Fintype.sum_prod_type] using! congrFun₂ ((this j l).trans ((congrArg _ (mul_comm ..)).trans (this l j).symm)) p.2 r.2
  · obtain ⟨r, s, z, -, -, -, eq⟩ := key 0 α (fun _ : Unit => i) _ (DigitsOn.finite (Set.finite_range x)) fun _ => ⟨h, z⟩
    obtain rfl | ne := eq_or_ne T ∅
    exacts [by simpa [Koszul.d_apply] using (congrFun (eq () ∅ rfl) p).symm, (mem_total.1 h T).2 (by simpa) p]
  obtain ⟨r, s, z, hr, hs, hz, eq⟩ := key _ α φ x hx h
  let u (i) (p : Finset σ × _) := (if #p.1 = q then Φ α q (φ i) (z i p.1) else 0) p.2
  refine ⟨fun i => r i • u i, .smul (.of fun ψ p => Digits.cases (f := fun T i => u (ψ i) (T, (p i).2)) (fun T => ?_) (p · |>.1)) hr,
    fun i => ⟨Submodule.smul_mem _ _ (mem_total.2 fun T => ⟨?_, by simp +contextual [u]⟩), funext fun ⟨T, p⟩ => ?_⟩⟩
  · by_cases c : #T = q <;> simp only [u, c, ite_true, ite_false]
    exacts [(S.F.coords_digits (p · |>.2.2) ((sa q).comp _) ((hz T).1.comp ψ)).map (S.π α), .const 0]
  · simp only [u]; split
    next c => exact mem (hs i) (c ▸ (hz T).2 i)
    exact zero_mem _
  beta_reduce; rw [map_smul]
  obtain c | c := eq_or_ne #T (q + 1)
  · exact congrFun ((congrArg (r i • ·) (diff (x := u i) (f := z i) (fun T c => ⟨by simp only [u, c, ite_true], _, c ▸ ((hz T).2 i).1⟩) c)).trans (eq i T c)) p
  rw [(mem_total.1 (h i).1 T).2 (by simpa)]
  exact mul_eq_zero_of_right (r i) (congrFun ((lin_cube (m q · (φ i)) α (u i) T).trans (sum_eq_zero fun j z => by
    rw [← card_erase_add_one z] at c; simp [u, ne_of_apply_ne (· + 1) c, ← Pi.zero_def])) p)

end Arakelov.Digit.Setup
