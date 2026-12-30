import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Defect
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Basic
namespace ArtinSoluble.L.Purity₂.PurityWithLines
open PreBlocks Subgroup
variable {k Γ Γ' : Type} [Field k] [Group Γ] [Group Γ'] {N M L A : Subgroup Γ}

theorem reach_comap (f : Γ' →* Γ) (h : Reach L M) : Reach (L.comap f) (M.comap f) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .tail ih ⟨comap_mono s.1, commutator_le.2 fun a i b j => by
      rw [mem_comap, map_commutatorElement]; exact commutator_le.1 s.2 _ i _ j⟩

theorem reach_map (f : Γ →* Γ') (h : Reach L M) : Reach (L.map f) (M.map f) := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .tail ih ⟨map_mono s.1, by rw [← map_commutator]; exact map_mono s.2⟩

theorem reach_nilpotent [Group.IsNilpotent Γ] : ∀ H : Subgroup Γ, Reach ⊤ H := by
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ => ∀ H : Subgroup G, Reach ⊤ H) Γ
    (fun G _ _ H => Subsingleton.elim H ⊤ ▸ .refl) fun G _ _ ih H => ?_
  have := reach_comap (QuotientGroup.mk' _) (ih (H.map (QuotientGroup.mk' _)))
  rw [comap_top, comap_map_eq, QuotientGroup.ker_mk'] at this
  refine .tail this ⟨le_sup_left, commutator_le.2 fun _ i _ j => ?_⟩
  obtain ⟨a, ha, z, hz, rfl⟩ := mem_sup_of_normal_right.1 i
  obtain ⟨b, hb, y, hy, rfl⟩ := mem_sup_of_normal_right.1 j
  have : a * z * (b * y) * (a * z)⁻¹ * (b * y)⁻¹ = a * b * a⁻¹ * b⁻¹ := calc
    _ = a * b * (y * a⁻¹) * (b * y)⁻¹ := by rw [mul_assoc a z, ← mem_center_iff.1 hz (b * y)]; group
    _ = _ := by rw [← mem_center_iff.1 hy a⁻¹]; group
  rw [commutatorElement_def, this]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

theorem reach_pgroup [N.Normal] [N.FiniteIndex] {p n : ℕ} (hp : p.Prime) (h : N.relIndex A = p ^ n) (a : N ≤ L) (b : L ≤ A) : Reach A L := by
  have := Fact.mk hp
  have := (IsPGroup.of_card (G := A ⧸ N.subgroupOf A) h).isNilpotent
  have := reach_map A.subtype (reach_comap (QuotientGroup.mk' _) (reach_nilpotent ((L.subgroupOf A).map (QuotientGroup.mk' (N.subgroupOf A)))))
  rwa [comap_top, comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact fun _ i => a i), map_subgroupOf_eq_of_le b,
    ← MonoidHom.range_eq_map, range_subtype] at this

theorem abelian [N.Normal] (h : IsCyclic (L.map (QuotientGroup.mk' N))) : ⁅L, L⁆ ≤ N := commutator_le.2 fun a i b j => by
  refine (QuotientGroup.ker_mk' N).le ?_
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  exact congrArg Subtype.val (h.commGroup.mul_comm ⟨_, a, i, rfl⟩ ⟨_, b, j, rfl⟩)

theorem abelian_prime [N.Normal] (h : (N.relIndex M).Prime) : ⁅M, M⁆ ≤ N :=
  have := Fact.mk h
  abelian (isCyclic_of_prime_card (p := N.relIndex M) (by rw [← relIndex_ker, QuotientGroup.ker_mk']))

theorem exists_cyclic (N : Subgroup Γ) [N.Normal] (g : Γ) : ∃ L, N ≤ L ∧ g ∈ L ∧ ⁅L, L⁆ ≤ N ∧ ∀ H, N ≤ H → g ∈ H → L ≤ H :=
  ⟨N ⊔ zpowers g, le_sup_left, mem_sup_right (mem_zpowers g),
    abelian (by rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq, MonoidHom.map_zpowers]; infer_instance),
    fun _ a b => sup_le a (zpowers_le.2 b)⟩

variable {B : Blocks k Γ} {F : Subgroup Γ → (Γ → kˣ) → B.Pt → k} {T : Set B.S} {x x₀ e : B.Pt} {s s' : B.S} {η η' : Γ → kˣ} {φ : B.X → k}

def Stab (T : Set B.S) : Prop := ∀ g : Γ, ∀ s ∈ T, g • s ∈ T

theorem Stab.iff (h : Stab T) (g : Γ) : g • s ∈ T ↔ s ∈ T := ⟨fun i => by simpa using h g⁻¹ _ i, h g s⟩
theorem Stab.compl (h : Stab T) : Stab Tᶜ := fun g _ n => mt (h.iff g).1 n
theorem Stab.orb (h : Stab T) (i : s ∈ T) : orb L s ⊆ T := by rintro _ ⟨g, -, rfl⟩; exact h g s i

noncomputable def cut (T : Set B.S) (x : B.Pt) : B.Pt := (B.slot ⁻¹' T).indicator x

theorem cut_on : B.VanishesOutsideSlots T (cut T x) := fun _ n => Set.indicator_of_notMem (s := B.slot ⁻¹' T) n _
theorem Stab.inv (h : Stab T) (i : Inv L x) : Inv L (cut T x) := fun l m r => by
  classical simp only [cut, Set.indicator_apply, Set.mem_preimage, B.slot_smul, h.iff, i l m r]

theorem orb_le (ns : NonSplit N M s) : orb M s ⊆ orb N s := by rintro _ ⟨g, i, rfl⟩; exact ns g i

theorem row_up (le : N ≤ M) (ns : NonSplit N M s) (c : CharOf N M η) (h : B.IsRow M η s φ) : B.IsRow N 1 s φ :=
  ⟨fun l i r => by simp [h.eig l (le i) r, c.triv l i], h.on.mono (orb_le ns)⟩

theorem col_up (le : N ≤ M) (ns : NonSplit N M s) (c : CharOf N M η) (h : B.IsCol M η s e) : B.IsCol N 1 s e :=
  ⟨h.mem, fun l i r => by simp [h.eig l (le i) r, c.triv l i], h.on.mono (orb_le ns)⟩

theorem eq_of_sameAt (le : N ≤ M) (ns : NonSplit N M s) (c : CharOf N M η) (c' : CharOf N M η') (h : SameAt M s η η') : ∀ g ∈ M, η g = η' g := fun g i => by
  obtain ⟨n, j, e⟩ := ns g i
  have j := inv_mem j
  simpa [c.isChar _ (le j) _ i, c'.isChar _ (le j) _ i, c.triv _ j, c'.triv _ j] using h _ (mul_mem (le j) i) (by rw [mul_smul, ← e, inv_smul_smul])

variable (t : B.Tower N ⊤ 1 F)
include t

theorem form (le : N ≤ L) (r : Reach ⊤ L) (c : CharOf N L η) : B.IsForm L η (F L η) := by simpa using t.isForm L η le r c
theorem isForm_trivialCharacter : B.IsForm N 1 (F N 1) := form t le_rfl t.reach .one
theorem normal : N.Normal := ⟨fun x i g => t.galois.2 g trivial x i⟩
theorem conj (n : L.Normal) (le : N ≤ L) (r : Reach ⊤ L) (g : Γ) (i : Inv L x) : F L 1 (tr g x) = F L 1 x :=
  t.conj L 1 le r .one g trivial (fun m i => ⟨n.conj_mem m i g, rfl⟩) x i
theorem form_translate_of_invariant (g : Γ) (i : Inv N x) : F N 1 (tr g x) = F N 1 x := conj t (normal t) le_rfl t.reach g i

variable [CharZero k] [IsAlgClosed k]

theorem factor (le : N ≤ L) (r : Reach ⊤ L) (ab : ⁅L, L⁆ ≤ N) : ∃ (κ : Type) (_ : Fintype κ) (θ : κ → Γ → kˣ), Lists N L θ ∧
    ∃ c, ∀ x, Inv L x → F N 1 x = c * ∏ i, F L (θ i) x := by
  have := (isForm_trivialCharacter t).finite
  obtain ⟨κ, _, θ, li, -⟩ := WreathDefect.exists_lists le ab (1 : Γ → kˣ)
  exact ⟨κ, _, θ, li, by simpa using t.artin L N 1 le_rfl r .one κ θ li⟩

theorem bottom_ne (i : Inv (⊤ : Subgroup Γ) x) (r : Reach ⊤ L) (le : N ≤ L) (ne : F L 1 x ≠ 0) : F ⊤ 1 x ≠ 0 := by
  have := (isForm_trivialCharacter t).finite
  induction r with
  | refl => exact ne
  | @tail M L r s ih =>
    have := finiteIndex_of_le le
    obtain ⟨κ, _, θ, li, off, su⟩ := WreathDefect.exists_lists s.1 s.2 (1 : Γ → kˣ)
    obtain ⟨j, e⟩ := su 1 .one
    have e : θ j = 1 := funext fun g => (em (g ∈ M)).elim (e g) (off j g)
    obtain ⟨c, h⟩ := t.artin M L 1 le r .one κ θ li
    rw [h x (i.mono le_top)] at ne
    exact ih (le.trans s.1) (by simpa [e] using Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) j (by simp))

def Freezes (M : Subgroup Γ) (T : Set B.S) (f : B.Pt → k) (x₀ : B.Pt) : Prop :=
  ∀ x, Inv M x → ∃ c, ∀ y, Inv M y → B.VanishesOutsideSlots T y → f (x + y) = c * f (x₀ + cut T (x - x₀) + y)

theorem freezes_of_not_coupled (le : N ≤ M) (r : Reach ⊤ M) (ab : ⁅M, M⁆ ≤ N) (st : Stab T)
    (h : ∀ η, CharOf N M η → ∀ s ∈ T, ∀ s' ∈ Tᶜ, ¬ B.Coupled M (F M η) s s') (i₀ : Inv M x₀) (ne : F N 1 x₀ ≠ 0) : Freezes M T (F N 1) x₀ := by
  obtain ⟨κ, _, θ, li, c, e⟩ := factor t le r ab
  rw [e _ i₀] at ne
  refine fun x i => ⟨∏ j, F M (θ j) (x₀ + cut Tᶜ (x - x₀)) / F M (θ j) x₀, fun y hy on => ?_⟩
  rw [e _ (i.add hy), e _ ((i₀.add (st.inv (i.sub i₀))).add hy), mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg _ (Fintype.prod_congr _ _ fun j => ?_)
  have n := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) j (by simp)
  have := (form t le r (li.char j)).mix_eq_zero (h _ (li.char j)) i₀ ((st.inv (i.sub i₀)).add hy) (st.compl.inv (i.sub i₀)) (cut_on.add on) cut_on
  rw [mix, show x₀ + (cut T (x - x₀) + y) + cut Tᶜ (x - x₀) = x + y by simp only [cut, Set.preimage_compl, Set.indicator_compl]; abel, ← add_assoc] at this
  field_simp; linear_combination this

def Double (N : Subgroup Γ) (T : Set B.S) (f : B.Pt → k) (x₀ : B.Pt) (s s' : B.S) : Prop :=
  ∃ (d : B.Pt) (φ φ' : Bool → B.X → k) (e e' : Bool → B.Pt), Inv N d ∧ B.VanishesOutsideSlots T d ∧
    (∀ l, B.IsRow N 1 s (φ l) ∧ B.IsCol N 1 s (e l) ∧ B.IsRow N 1 s' (φ' l) ∧ B.IsCol N 1 s' (e' l)) ∧ f (x₀ + d) ≠ 0 ∧
    ∀ i l, mix f (x₀ + d) (φ i • e l) (φ' l • e' l) ≠ 0 ↔ i = l

theorem single (le : N ≤ M) (r : Reach ⊤ M) {κ : Type} [Fintype κ] {θ : κ → Γ → kˣ} (li : Lists N M θ) {c : k}
    (eq : ∀ x, Inv M x → F N 1 x = c * ∏ i, F M (θ i) x) (n0 : ∃ a ∈ pts B M, F N 1 (0 + a) ≠ 0) (ns : NonSplit N M s) (ns' : NonSplit N M s')
    (h : ∀ η, CharOf N M η → B.Coupled M (F M η) s s') (j : κ) :
    ∃ φ e φ' e', B.IsRow M (θ j) s φ ∧ B.IsCol M (θ j) s e ∧ B.IsRow M (θ j) s' φ' ∧ B.IsCol M (θ j) s' e' ∧
      ∃ a ∈ pts B M, mix (F N 1) (0 + a) (φ • e) (φ' • e') ≠ 0 := by
  classical
  have fN := isForm_trivialCharacter t
  have fM := fun j => form t le r (li.char j)
  have sub : pts B M ≤ pts B N := fun _ i => Inv.mono i le
  obtain ⟨x, y, y', hx, hy, hy', on, on', n⟩ := h _ (li.char j)
  obtain ⟨d, hd, φ, e, φ', e', a, b, a', b', n⟩ := (fM j).exists_rankOne hx hy hy' on on' n
  obtain ⟨z, hz, n, n'⟩ := ((fM j).polyOn_mix .zero le_rfl (a.inv_smul b) (a'.inv_smul b')).exists_ne₂ (fN.polyOn .zero sub)
    ⟨x + d, hx.add (dirs_le_pts hd), by rwa [zero_add]⟩ n0
  refine ⟨φ, e, φ', e', a, b, a', b', z, hz, ?_⟩
  rw [zero_add] at n n' ⊢
  obtain ⟨C, hC⟩ : ∃ C : k, ∀ d : B.Pt, d ∈ B.dirs M (θ j) {s | NonSplit N M s} → F N 1 (z + d) = C * F M (θ j) (z + d) := by
    refine ⟨c * ∏ i ∈ {j}ᶜ, F M (θ i) z, fun d hd => ?_⟩
    have iz : Inv M (z + d) := Inv.add hz (dirs_le_pts hd)
    rw [eq _ iz, Fintype.prod_eq_prod_compl_mul j, ← mul_assoc, Finset.prod_congr rfl fun i m => (fM i).null _ z iz hz fun r => ?_]
    rw [Pi.add_apply, add_sub_cancel_left]
    exact mem_null_of_mem_dirs_of_not_sameAt (T := {s | NonSplit N M s}) (li.char i).isChar (li.char j).isChar
      (fun s ns sa => Finset.mem_compl.1 m (Finset.mem_singleton.2 (li.inj i j (eq_of_sameAt le ns (li.char i) (li.char j) sa)))) hd r
  have m := a.smul_mem_directions_of_mem (T := {s | NonSplit N M s}) b ns
  have m' := a'.smul_mem_directions_of_mem (T := {s | NonSplit N M s}) b' ns'
  have h0 := hC 0 (zero_mem _)
  rw [add_zero] at h0
  refine Eq.trans_ne ?_ (mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul (h0.symm.trans_ne n'))) n)
  rw [mix, mix, add_assoc, h0, hC _ m, hC _ m', hC _ (add_mem m m')]; ring

theorem double (le : N ≤ M) (r : Reach ⊤ M) (pr : (N.relIndex M).Prime) (st : Stab T) (i₀ : Inv M x₀) (ne : F N 1 x₀ ≠ 0)
    (fr : Freezes M T (F N 1) x₀) (hs : s ∈ T) (hs' : s' ∈ T) (ns : NonSplit N M s) (ns' : NonSplit N M s')
    (h : ∀ η, CharOf N M η → B.Coupled M (F M η) s s') : Double N T (F N 1) x₀ s s' := by
  classical
  have := normal t
  have fN := isForm_trivialCharacter t
  obtain ⟨κ, _, θ, li, c, eq⟩ := factor t le r (abelian_prime pr)
  have sub : pts B M ≤ pts B N := fun _ i => Inv.mono i le
  have n0 : ∃ a ∈ pts B M, F N 1 (0 + a) ≠ 0 := ⟨x₀, i₀, by simpa⟩
  choose φ e φ' e' a b a' b' n using single t le r li eq n0 ns ns' h
  have iy := fun j => (a j).inv_smul (b j)
  have iy' := fun j => (a' j).inv_smul (b' j)
  obtain ⟨x, hx, n⟩ := PolyOn.exists_ne (U := pts B M) (x := 0) (u := fun o : Option κ => o.elim (F N 1) fun j z => mix (F N 1) z (φ j • e j) (φ' j • e' j))
    (by rintro (_ | j); exacts [fN.polyOn .zero sub, fN.polyOn_mix .zero sub ((iy j).mono le) ((iy' j).mono le)]) (by rintro (_ | j); exacts [n0, n j])
  rw [zero_add] at n
  obtain ⟨o⟩ : Nonempty (Bool ↪ κ) := Function.Embedding.nonempty_of_card_le (li.card ▸ pr.two_le)
  obtain ⟨C, hC⟩ := fr x hx
  have h0 := hC 0 .zero fun _ _ => rfl
  rw [add_zero, add_zero] at h0
  have id := st.inv (Inv.sub hx i₀)
  refine ⟨_, fun l => φ (o l), fun l => φ' (o l), fun l => e (o l), fun l => e' (o l), id.mono le, cut_on,
    fun l => ⟨row_up le ns (li.char _) (a _), col_up le ns (li.char _) (b _), row_up le ns' (li.char _) (a' _), col_up le ns' (li.char _) (b' _)⟩,
    right_ne_zero_of_mul (h0.symm.trans_ne (n none)), fun i l => ⟨fun z => o.injective (li.inj _ _ fun g m => ?_), ?_⟩⟩
  · by_contra d
    have : ∀ z, Inv M z → F N 1 (z + φ (o i) • e (o l)) = F N 1 z := fun z hz => by
      have ro := row_up le ns (li.char _) (a (o i))
      have co := col_up le ns (li.char _) (b (o l))
      have := form_translate_of_invariant t g⁻¹ ((hz.mono le).add (ro.inv_smul co))
      rw [show tr g⁻¹ (z + φ (o i) • e (o l)) = z + ((θ (o i) g : k)⁻¹ * θ (o l) g) • φ (o i) • e (o l) by
        ext r; simp [tr, hz g m r, (a _).eig g m r, (b _).eig g m r]; module, fN.affine _ _ _ _ (hz.mono le) ro co] at this
      refine mul_left_cancel₀ (a := (θ (o i) g : k)⁻¹ * θ (o l) g - 1) ?_ (by linear_combination this)
      rw [Ne, sub_eq_zero, inv_mul_eq_one₀ (Units.ne_zero _)]; exact fun h => d (Units.ext h)
    apply z
    rw [mix, add_right_comm _ (φ (o i) • e (o l)), this _ (i₀.add id), this _ ((i₀.add id).add (iy' (o l))), sub_self]
  · rintro rfl z
    have on := ((b (o i)).on.smul_left (φ (o i))).mono (st.orb hs)
    have on' := ((b' (o i)).on.smul_left (φ' (o i))).mono (st.orb hs')
    apply n (some (o i))
    simp only [Option.elim, mix] at z ⊢
    rw [add_assoc, h0, hC _ (iy (o i)) on, hC _ (iy' (o i)) on', hC _ ((iy (o i)).add (iy' (o i))) (on.add on'), ← add_assoc]
    linear_combination C ^ 2 * z

end ArtinSoluble.L.Purity₂.PurityWithLines
