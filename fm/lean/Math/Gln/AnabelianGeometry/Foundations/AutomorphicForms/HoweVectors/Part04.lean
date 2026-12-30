import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem exists_addChar_eq_mul_of_ne_one {F : Type} [Field F] [Finite F] [CharZero Om] (χ : AddChar F Om) {ψ : AddChar F Om} (h : ψ ≠ 1) : ∃ c, ∀ x, χ x = ψ (c * x) := by
  have := Fintype.ofFinite F
  by_contra! H
  have a : ∀ c : F, ∑ x, χ (-x) * ψ (c * x) = 0 := fun c => by
    refine AddChar.sum_eq_zero_of_ne_one (ψ := χ⁻¹ * ψ.mulShift c) fun E => ?_
    obtain ⟨x, hx⟩ := H c
    exact hx (DFunLike.congr_fun (inv_mul_eq_one.1 E) x)
  have b : ∑ c : F, ∑ x, χ (-x) * ψ (c * x) = 0 := Finset.sum_eq_zero fun c _ => a c
  rw [Finset.sum_comm] at b
  simp only [← Finset.mul_sum, AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one h)] at b
  simp at b

theorem exists_addChar_residue_eq (O : ValuationSubring K) {f : AddChar K Om} (h : ∀ x, O.valuation x < 1 → f x = 1) :
    ∃ f' : AddChar (Lo.κ O) Om, ∀ x : O, f' (IsLocalRing.residue O x) = f x := by
  obtain ⟨s, hs⟩ := (IsLocalRing.residue_surjective (R := O)).hasRightInverse
  have e : ∀ x : O, f (s (IsLocalRing.residue O x)) = f x := fun x => by
    have h1 : x - s (IsLocalRing.residue _ x) ∈ IsLocalRing.maximalIdeal O := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hs, sub_self]
    have := h _ ((O.valuation_lt_one_iff _).1 h1)
    rw [← mul_one (f (s _)), ← this, ← f.map_add_eq_mul]
    simp
  refine ⟨⟨fun a => f (s a), by simpa using e 0, fun a b => ?_⟩, e⟩
  have := e (s a + s b)
  rw [map_add, hs, hs] at this
  rw [this, ← f.map_add_eq_mul]; rfl

theorem exists_mulShift_fr_and_eq_on_integers {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {ψ' χ : AddChar K Om} (f : Lo.Fr V.1 π ψ')
    (h : ∀ x, V.1.valuation x < 1 → χ x = 1) (h' : ∃ x ∈ V.1, χ x ≠ 1) :
    ∃ c : K, c ≠ 0 ∧ Lo.Fr V.1 π (ψ'.mulShift c) ∧ ∀ x ∈ V.1, χ x = ψ'.mulShift c (x / π) := by
  have := f.1
  have := f.2.2.2.1
  obtain ⟨χ₁, e1⟩ := exists_addChar_residue_eq V.1 h
  obtain ⟨ψ₁, e2⟩ := exists_addChar_residue_eq V.1 (f := ψ'.mulShift (π : K)⁻¹) fun x hx => f.2.2.2.2.1 _ (by
    have : Lo.IsDivisibleByUniformizerPow V.1 π x 1 := dv_iff_valuation_le_zpow.2 (by rw [zpow_one]; exact hπ.2 _ hx)
    rwa [Lo.IsDivisibleByUniformizerPow, zpow_one, div_eq_inv_mul] at this)
  obtain ⟨c, hc⟩ := exists_addChar_eq_mul_of_ne_one χ₁ (ψ := ψ₁) fun E => by
    obtain ⟨x, hx, n⟩ := f.2.2.2.2.2
    have := e2 ⟨x, hx⟩
    rw [E] at this
    exact n (by rw [div_eq_inv_mul]; exact this.symm)
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective c
  have e : ∀ x ∈ V.1, χ x = ψ'.mulShift c (x / π) := fun x hx => by
    have := hc (IsLocalRing.residue _ ⟨x, hx⟩)
    rw [← map_mul, e1, e2] at this
    refine this.trans (congrArg ψ' ?_)
    show _ * (_ * x) = _ * _
    ring
  obtain ⟨x, hx, n⟩ := h'
  exact ⟨c, fun E => n (by rw [e x hx, E]; simp), ⟨f.1, f.2.1, f.2.2.1, this, fun y hy => f.2.2.2.2.1 _ (mul_mem c.2 hy), x, hx, e x hx ▸ n⟩, e⟩

theorem mem_Kx_and_valuation_lt_one_of_iw {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {b : GL (Fin k) K} (h : Lo.InProUnipotentIwahori V.1 π b) :
    b ∈ Kx k V ∧ ∀ i j, j ≤ i → V.1.valuation ((b.val - 1) i j) < 1 := by
  have h0 : ∀ i j, (b.val - 1) i j ∈ V.1 := fun i j => divisible_zero_iff_mem.1 (uniformizer_pow_divisible_mono hπ (h i j) (by split_ifs <;> simp))
  have h1 : ∀ i j, j ≤ i → V.1.valuation ((b.val - 1) i j) < 1 := fun i j l => by
    have := dv_iff_valuation_le_zpow.1 (h i j)
    rw [if_neg (not_lt.2 l), zpow_one] at this
    exact this.trans_lt hπ.1
  have o1 : ∀ i j, (1 : Matrix (Fin k) (Fin k) K) i j ∈ V.1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨mem_Kx_of_sub_one_mem h0 fun i j => sub_mem ?_ (o1 i j), h1⟩
  refine divisible_zero_iff_mem.1 (inv_entry_divisible_of_valuation_det (π := π) (n := 0) (fun i j => by simpa using add_mem (h0 i j) (o1 i j)) ?_ i j)
  set M : Matrix (Fin k) (Fin k) V.1 := Matrix.of fun i j => ⟨_, h0 i j⟩ with hM
  have e1 : V.1.subtype.mapMatrix (M + 1) = b.val := by rw [map_add, map_one, ← eq_sub_iff_add_eq]; rfl
  have e2 : ∀ i j, j ≤ i → (IsLocalRing.residue V.1).mapMatrix M i j = 0 := fun i j l =>
    (IsLocalRing.residue_eq_zero_iff _).2 ((V.1.valuation_lt_one_iff _).2 (h1 i j l))
  have u : IsUnit (M + 1).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_add, map_one, Matrix.det_of_isUpperTriangular]
    · simp only [Matrix.add_apply, e2 _ _ le_rfl]; simp
    · intro i j l
      rw [Matrix.add_apply, e2 i j (le_of_lt l), Matrix.one_apply_ne (show i ≠ j from ne_of_gt l), add_zero]
  rw [← e1, ← RingHom.map_det, pow_zero]
  exact (V.1.valuation_eq_one_iff _).1 u

theorem pw_mem_mirabolicSubgroup (π : Kˣ) {a : Fin (k + 1) → ℤ} (h : a (Fin.last k) = 0) : Lo.pw π a ∈ MirabolicSubgroup k K := by
  rw [mem_mirabolicSubgroup_iff, ← mir_iff_vecMul_lastRowVector]
  intro b
  show Matrix.diagonal _ _ _ = _
  simp [Matrix.diagonal_apply, h, eq_comm]

theorem mir_iff_mem_mirabolicSubgroup {x : GL (Fin (k + 1)) K} : IsMirabolicMatrix x ↔ x ∈ MirabolicSubgroup k K := by rw [mem_mirabolicSubgroup_iff, mir_iff_vecMul_lastRowVector]

theorem apply_pw_ne_zero_of_mir (hl : Lo.HoweSubgroupProperties) {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {ψ' : AddChar K Om} (f : Lo.Fr V.1 π ψ') {m : ℕ} (hm : 1 ≤ m)
    {F : GL (Fin (k + 1)) K → Om} (l : Lo.IsLeftWhittakerEquivariant ψ' F) (r : ∀ x h, Cong V m h → F (x * h) = ψ' (Lo.sd h / (π : K) ^ (2 * m)) * F x)
    {p : GL (Fin (k + 1)) K} (hp : IsMirabolicMatrix p) (n : F p ≠ 0) : F (Lo.pw π fun i => 2 * m * (((i : ℕ) : ℤ) - k)) ≠ 0 := by
  obtain ⟨l1, -, l3⟩ := hl K V.1 π Om ψ' k f m hm
  set d : GL (Fin (k + 1)) K := Lo.pw π fun i => 2 * m * (((i : ℕ) : ℤ) - k) with hd
  have r' : ∀ x h, Lo.InHoweSubgroup V.1 π m h → F (x * h * d) = ψ' (Lo.sd h) * F (x * d) := fun x h hh => by
    obtain ⟨a, b⟩ := howeGroup_conj_congruent_and_superdiagonal_sum hπ rfl hh (by simpa using (l1 1 h (one_mem_howeGroup _ _ _) hh).1)
    have := r (x * d) _ a
    rw [Lo.sd, b] at this
    rw [← this]
    refine congrArg F ((by group : _ = x * d * (d⁻¹ * h * d)).trans (congrArg _ (Units.ext (sub_left_injective (b := 1) (Matrix.ext fun i j => ?_)))))
    simp only [hd, pw_inv_mul_mul_pw_sub_one_apply]
    congr 2; ring
  obtain ⟨u, h, a, b, c⟩ := l3 (fun x => F (x * d)) (fun u x hu => by simp only [mul_assoc]; exact l u _ hu) (fun x h _ => r' x h) (p * d⁻¹)
    (mir_iff_mem_mirabolicSubgroup.2 (mul_mem (mir_iff_mem_mirabolicSubgroup.1 hp) (inv_mem (pw_mem_mirabolicSubgroup π (by simp))))) (by simpa using n)
  refine fun H => n ?_
  rw [mul_inv_eq_iff_eq_mul.1 c, r' _ _ b, l _ _ a, H]; simp

theorem apply_pw_inv_ne_zero_of_mir (hl : Lo.IwL) {V : P ka K} {π e : Kˣ} {ψ' : AddChar K Om} (f : Lo.Fr V.1 π ψ') {Ψ : K → Om} (hΨ : ∀ x, Ψ (x * e) = ψ' (x / π))
    {F : GL (Fin (k + 1)) K → Om} (l : ∀ n x, Lo.Up n → F (n * x) = Ψ (Lo.sd n) * F x) (r : ∀ x h, IsMirabolicMatrix h → Lo.InProUnipotentIwahori V.1 π h → F (x * h) = ψ' (Lo.sd h / π) * F x)
    {p : GL (Fin (k + 1)) K} (hp : IsMirabolicMatrix p) (n : F p ≠ 0) : F (Lo.pw e fun i => ((i : ℕ) : ℤ) - k)⁻¹ ≠ 0 := by
  set d : GL (Fin (k + 1)) K := Lo.pw e fun i => ((i : ℕ) : ℤ) - k with hd
  have l' : ∀ u x, Lo.Up u → F (d⁻¹ * (u * x)) = ψ' (Lo.sd u / π) * F (d⁻¹ * x) := fun u x hu => by
    have cj := pw_inv_mul_mul_pw_sub_one_apply e (fun i => ((i : ℕ) : ℤ) - k) u
    rw [← hd] at cj
    rw [(by group : d⁻¹ * (u * x) = d⁻¹ * u * d * (d⁻¹ * x)), l, ← hΨ, Lo.sd, Lo.sd, Finset.sum_mul]
    · congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa [Matrix.one_apply_ne (Fin.castSucc_lt_succ).ne] using cj i.castSucc i.succ
    · intro a b hab
      have := cj a b
      rwa [Matrix.sub_apply, Matrix.sub_apply, hu a b hab, Matrix.one_apply, sub_self, zero_mul, sub_eq_zero] at this
  have mp := mul_mem (pw_mem_mirabolicSubgroup e (a := fun i => ((i : ℕ) : ℤ) - k) (by simp)) (mir_iff_mem_mirabolicSubgroup.1 hp)
  obtain ⟨u, h, a, b, c⟩ := (hl K V.1 π Om ψ' k f).1 (fun x => F (d⁻¹ * x)) l' (fun x h a b => by simp only [← mul_assoc]; exact r _ h a b) (d * p)
    (mir_iff_mem_mirabolicSubgroup.2 mp) (by simpa using n)
  have mu : IsMirabolicMatrix u := fun j => by rw [a _ j (Fin.le_last j)]; simp only [eq_comm]
  rw [← hd, c] at mp
  refine fun H => n ?_
  rw [eq_inv_mul_iff_mul_eq.2 c, l' _ _ a, r _ _ (mir_iff_mem_mirabolicSubgroup.2 ((Subgroup.mul_mem_cancel_left _ (mir_iff_mem_mirabolicSubgroup.1 mu)).1 mp)) b, H]; simp

variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {φ W : Fam ka K (k + 1) → Om}

theorem update_mul_eq_update_mul_mulSingle₂ (g : Fam ka K k) (z : P ka K) (x h : GL (Fin k) K) : Function.update g z (x * h) = Function.update g z x * Pi.mulSingle z h := by
  funext U
  by_cases hU : U = z
  · subst hU; simp
  · simp [hU]

theorem apply_update_unipotent_mul (hW : IsWhittakerFunction₂ om ψ φ W) {g : Fam ka K (k + 1)} (hg : W g ≠ 0) (z : P ka K) (n x : GL (Fin (k + 1)) K) (hn : Lo.Up n) :
    W (Function.update g z (n * x)) = ψ (om (Pi.single z (Lo.sd n))) * W (Function.update g z x) := by
  have ag : IsAdelicFamily g := by_contra fun H => hg (hW.2.1 g H)
  have a : IsAdelicFamily (Function.update g z x) := by
    rw [← mul_inv_cancel_left (g z) x, update_mul_eq_update_mul_mulSingle₂, Function.update_eq_self]
    exact adelic_mul ag (adelic_mulSingle _ _)
  rw [← (unipotent_character_mulSingle hn).2, ← hW.1 _ _ (unipotent_character_mulSingle (om := om) (ψ := ψ) hn).1 a]
  refine congrArg W (funext fun U => ?_)
  by_cases hU : U = z
  · subst hU; simp
  · simp [hU]

theorem apply_piecewise_ne_zero_of_update {S : Finset (P ka K)} {d g : Fam ka K (k + 1)} (h : ∀ z ∈ S, ∀ g, W g ≠ 0 → IsMirabolicMatrix (g z) → W (Function.update g z (d z)) ≠ 0)
    (hg : ∀ z ∈ S, IsMirabolicMatrix (g z)) (n : W g ≠ 0) : W (fun V => if V ∈ S then d V else g V) ≠ 0 := by
  induction S using Finset.induction_on with
  | empty => simpa using n
  | insert z T hz ih =>
    have := h z (by simp) _ (ih (fun y hy => h y (by simp [hy])) fun y hy => hg y (by simp [hy])) (by simpa [hz] using hg z (by simp))
    convert this using 2
    funext U
    by_cases hU : U = z
    · subst hU; simp
    · simp [hU]

theorem howeVector_lemma_of_whittakerUniqueness : G1 → WhittakerFunctionUniqueness₂ → Four → CuspFormTwistsAndAdjoints → FormDeterminedByMirabolicWhittaker → Lo.HoweSubgroupProperties → Lo.IwL → ScL := by
  intro g1 wu fo tw ln hl il ka K Om _ _ _ _ gen K0 om ψ k fr sq pi S v A m t t' χ φ φ' hsq hpi hK hv hm ⟨N, cf, ⟨x, ax, nx⟩, E⟩ ⟨N', cf', _, E'⟩ H H' T T'
  obtain ⟨-, ψv, fv, ev⟩ := (g1 ka K Om gen K0 om ψ k fr).1 v _ (hpi v)
  obtain ⟨c, c0, fc, ec⟩ := exists_mulShift_fr_and_eq_on_integers (hpi v) fv T.2.1 T.2.2.1
  have sc : ∀ (t : K) (f : Fam ka K (k + 1) → Om), ScT True v t χ f → ∀ h, IsMirabolicMatrix h → Lo.InProUnipotentIwahori v.1 (pi v) h → ∀ g, IsAdelicFamily g →
      f (g * Pi.mulSingle v h) = ψv.mulShift c (Lo.sd h / pi v) * f g := fun t f T h a b g hg => by
    obtain ⟨p, q⟩ := mem_Kx_and_valuation_lt_one_of_iw (hpi v) b
    have z : (h.val - 1) (Fin.last k) 0 = 0 := by rw [Matrix.sub_apply, a 0, Matrix.one_apply]; simp only [eq_comm, sub_self]
    rw [T.2.2.2 g hg h p q fun _ => a, z, zero_div, add_zero, ← ec, Lo.sd]
    obtain ⟨u, hu⟩ := p
    exact sum_mem fun i _ => hu ▸ (u.val _ _).2
  have nz : ∀ V, V ∉ insert v S → 0 ∉ A V := fun V hV => have e := E V (mt val_mem_sS_iff_mem.1 hV)
    ((tw ka K Om gen K0 om ψ (k + 1) fr sq N φ φ V _ hsq (au_top_of_isFiniteOrderCuspForm cf) e.1 e.2).2.1 _ ⟨x, ax, nx⟩ e.2).2
  obtain ⟨y, key⟩ : ∃ y, ∀ f W : Fam ka K (k + 1) → Om, IsHeckeEigenOrZero sq (sS (insert v S)) A f → IsWhittakerFunction₂ om ψ f W → HoweAt om ψ pi S m f →
      (∀ h, IsMirabolicMatrix h → Lo.InProUnipotentIwahori v.1 (pi v) h → ∀ g, IsAdelicFamily g → f (g * Pi.mulSingle v h) = ψv.mulShift c (Lo.sd h / pi v) * f g) → W y = 0 → ∀ g, IsAdelicFamily g → f g = 0 := by
    let d : Fam ka K (k + 1) := fun V => if V = v then (Lo.pw (Units.mk0 c c0 / pi v / pi v ^ K0 v) fun i => ((i : ℕ) : ℤ) - k)⁻¹
      else Lo.pw (pi V) fun i => 2 * m * (((i : ℕ) : ℤ) - k)
    refine ⟨fun V => if V ∈ insert v S then d V else tp pi (t0 k K0) V, fun f W ⟨M, a, e⟩ hW H T y0 => ?_⟩
    simp only [val_mem_sS_iff_mem] at e
    refine ln ka K Om gen K0 om ψ k fr sq _ M f W A pi hsq hpi ⟨au_top_of_isFiniteOrderCuspForm a, fun V hV => ⟨(e V hV).1, nz V hV, (e V hV).2⟩⟩ hW fun g hg => by_contra fun ng => ?_
    refine apply_piecewise_ne_zero_of_update (S := insert v S) (d := d) (fun z hz g n mg => ?_) (fun z hz => by have := hg z; rwa [if_pos hz] at this) ng ?_
    · rcases Finset.mem_insert.1 hz with rfl | hz
      · simp only [d, if_true]
        refine apply_pw_inv_ne_zero_of_mir il fc (F := fun x => W (Function.update g z x)) (Ψ := fun x => ψ (om (Pi.single z x))) (fun x => ?_) (apply_update_unipotent_mul hW n z)
          (fun x h a b => by rw [update_mul_eq_update_mul_mulSingle₂]; exact whittaker_mul_right_eq_mul wu fr hW (adelic_mulSingle _ _) (T h a b) _) mg (by simpa using n)
        rw [AddChar.mulShift_apply, ev]
        congr 3
        push_cast [Units.val_mk0]
        ring
      · obtain ⟨-, ψ', f', e'⟩ := (g1 ka K Om gen K0 om ψ k fr).1 z _ (hpi z)
        simp only [hK z hz, zpow_zero, div_one] at e'
        simp only [d, if_neg (ne_of_mem_of_not_mem hz hv)]
        exact apply_pw_ne_zero_of_mir hl (hpi z) f' hm (F := fun x => W (Function.update g z x)) (fun u x hu => by rw [e']; exact apply_update_unipotent_mul hW n z u x hu)
          (fun x h a => by rw [update_mul_eq_update_mul_mulSingle₂, e']; exact whittaker_mul_right_eq_mul wu fr hW (adelic_mulSingle _ _) (fun g hg => H z hz g hg h a) _) mg (by simpa using n)
    · refine Eq.trans (congrArg W (funext fun V => ?_)) y0
      have := hg V
      split_ifs at this ⊢
      exacts [rfl, this]
  obtain ⟨W, hW, -⟩ := fo ka K Om gen K0 om ψ k fr N φ ⟨cf.1, cf.2.1, cf.2.2.1, cf.2.2.2.2⟩
  obtain ⟨W', hW', -⟩ := fo ka K Om gen K0 om ψ k fr N' φ' ⟨cf'.1, cf'.2.1, cf'.2.2.1, cf'.2.2.2.2⟩
  have wy : W y ≠ 0 := fun e => nx (key φ W ⟨N, cf, E⟩ hW H (sc t φ T) e x ax)
  refine ⟨W' y / W y, fun g hg => ?_⟩
  have := key _ _ (isHeckeEigenOrZero_smul_add g1 fr hpi (-(W' y / W y)) ⟨N, cf, E⟩ ⟨N', cf', E'⟩) ((wu ka K Om gen K0 om ψ k fr _ _ _ _ hW).2.1 _ hW')
    (fun z hz g hg h hh => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, H z hz g hg h hh, H' z hz g hg h hh]; ring)
    (fun h a b g hg => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sc t φ T h a b g hg, sc t' φ' T' h a b g hg]; ring)
    (by simp [wy]) g hg
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linear_combination this
end PadicSections.G.FunctionFieldLanglands.B2
