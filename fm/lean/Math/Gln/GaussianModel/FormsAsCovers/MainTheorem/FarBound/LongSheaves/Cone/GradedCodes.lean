import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.FormulaModule

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open Submodule (map_le_iff_le_comap comap_mono mem_sup_left mem_sup_right)
open Grand.Limit (Divisors)
open FormsAsCovers.Bound.Flat (Values)
open GaussianFoundations.Laurent (OpField)
open QuaternionForms (Gauge)
open Words (Pair length)
open scoped NNReal ENNReal

variable {N A α : Type} [Fintype α] [DecidableEq α] {𝒱 : Values} [AddCommGroup N] [Module 𝒱.R N] [AddCommGroup A] [Module 𝒱.R A] {W : Pair (Block α → N) 𝒱} {D p : Module.End 𝒱.R N}
  {B : α → Module.End 𝒱.R N} {G G' : Block α → Submodule 𝒱.R N} {U Z : Submodule 𝒱.R N} {e η : ℝ≥0}

local notation "𝐢" => LinearMap.single (Values.R 𝒱) fun _ : Block α => N
local notation "𝐈" => Submodule.map (formula D B false) (Pair.hi W)

variable (W D B p) in
abbrev nulls : Submodule 𝒱.R N := (𝐈 ⊔ W.lo).comap ((p.compLeft _ * Block.main.send D) ∘ₗ 𝐢 .main)

variable (D B p G) in
abbrev solutions (Z : Submodule 𝒱.R N) : Submodule 𝒱.R N := ((⨆ g, (G (.rel g)).map (p * B g)) ⊔ Z).comap (p * D)

set_option maxHeartbeats 400000 in
theorem nulls_le (w : Localises W G G' η) (sends : ∀ b, Sends W W (formula D B b)) (sub : G .sub ≤ G .main) (into : G .main ≤ (G .top).comap D ∧ ∀ a, G (.rel a) ≤ (G .top).comap (B a))
    (main : G .main ≤ (G .main).comap p) (top : G' .top ≤ (G' .top).comap p) (comm : Commute D p) (idem : ∀ x, p (p x) = p x) (inside : G .sub ≤ Z)
    (last : length 𝒱 (G .main ⊓ solutions D p B G (G' .top)) Z ≤ e) : length 𝒱 (G .main ⊓ nulls W D p B) Z ≤ ↑(e + 2 * η) := by
  have single {j x} (m : x ∈ G j) : 𝐢 j x ∈ Submodule.pi .univ G := Submodule.le_comap_single_pi G m
  let ins := 𝐢; unfold nulls; unfold solutions at last; set I := 𝐈
  let R := ((G .sub).map D ⊔ ⨆ g, (G (.rel g)).map (B g)).map (ins .top)
  have plain : R ≤ .pi .univ G := map_le_iff_le_comap.2 (le_trans (sup_le (map_le_iff_le_comap.2 (sub.trans into.1))
    (iSup_le fun g => map_le_iff_le_comap.2 (into.2 g))) fun _ => single)
  have first : length 𝒱 (I ⊔ W.lo) (R ⊔ W.lo) ≤ η := by
    rw [← sup_right_idem R]
    exact (length_sup _).trans (w.image (sends _) fun v m => ⟨_, Submodule.add_mem_sup ⟨_, m .sub trivial, rfl⟩
      (Submodule.sum_mem_iSup fun g => ⟨_, m (.rel g) trivial, rfl⟩), (formula_apply D B v).symm⟩)
  have second : length 𝒱 (.pi .univ G ⊓ (I ⊔ W.lo)) (.pi .univ G' ⊔ R) ≤ 2 * η := by
    grw [length_via (R ⊔ W.lo), (length 𝒱).mono_left inf_le_right, first, (length 𝒱).mono_left (inf_le_inf_right _ inf_le_left), sup_comm R, ← inf_sup_assoc_of_le _ plain, length_sup, w.pure]
    exact (two_mul _).ge
  rw [ENNReal.coe_add, add_comm]
  refine (length_via (.comap ((p.compLeft _ * Block.main.send D) ∘ₗ ins .main) (.pi .univ G' ⊔ R))).trans (add_le_add (le_trans ?_ (second.trans_eq (by simp))) (le_trans ?_ last))
  · rw [← (length 𝒱).map_left]
    exact (length 𝒱).mono_left (map_le_iff_le_comap.2 fun v i => 
      ⟨Set.mem_of_eq_of_mem (LinearMap.congr_fun ((Block.main : Block α).commute comm).symm (ins .main v)) (single (j := .top) (into.1 (main i.1))), i.2⟩)
  refine le_trans ?_ (length_sup (G .sub))
  rw [sup_eq_left.2 inside, inf_sup_assoc_of_le _ sub]
  refine (length 𝒱).mono_left (inf_le_inf inf_le_left fun v i => ?_)
  have all : (⨆ g, (G (.rel g)).map (B g)).map p = ⨆ g, (G (.rel g)).map (p * B g) := by simp only [Submodule.map_iSup, ← Submodule.map_comp]; rfl
  obtain ⟨a, x, _, ⟨_, y, rfl⟩, sum⟩ := Submodule.mem_sup.1 i
  obtain ⟨_, ⟨z, m, rfl⟩, b, y', rfl⟩ := Submodule.mem_sup.1 y
  refine (Submodule.sub_mem_iff_left _ (mem_sup_right m)).1 (mem_sup_left (Submodule.mem_sup.2 ⟨_, all.le ⟨b, y', rfl⟩, _, top (x .top trivial), ?_⟩))
  have : p (a .top + (D z + b)) = p (D v) := congr(p ($sum .top)).trans (idem _)
  rw [map_sub, Module.End.mul_apply, ← this]; simp; abel

theorem nulls_le_of (fin : ∀ k, length 𝒱 (G k) ⊥ ≠ ∞) (fills : length 𝒱 W.hi (.pi .univ G ⊔ W.lo) ≤ η) (pure : length 𝒱 (.pi .univ G ⊓ W.lo) (.pi .univ G') ≤ η)
    (sends : ∀ b, Sends W W (formula D B b)) (sub : G .sub ≤ G .main) (into : G .main ≤ (G .top).comap D ∧ ∀ a, G (.rel a) ≤ (G .top).comap (B a))
    (main : G .main ≤ (G .main).comap p) (top : G' .top ≤ (G' .top).comap p) (comm : Commute D p) (idem : ∀ x, p (p x) = p x) (inside : G .sub ≤ Z)
    (last : length 𝒱 (G .main ⊓ solutions D p B G (G' .top)) Z ≤ e) : length 𝒱 (G .main ⊓ nulls W D p B) Z ≤ ↑(e + 2 * η) := by
  have size : length 𝒱 (.pi .univ G) W.lo ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k (_ : k ∈ univ) => fin k) ((Gauge.anti_right _ (by simp)).trans (Gauge.pi _ G fun _ => ⊥).le)
  let V : Pair _ 𝒱 := ⟨W.hi ⊔ .pi .univ G, W.lo, ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨W.finite, size⟩) ((length 𝒱).sup_le_add W.hi (.pi .univ G) W.lo)⟩
  refine (Gauge.mono_left _ (inf_le_inf_left _ (comap_mono (sup_le_sup_right (Submodule.map_mono le_sup_left) _)))).trans (nulls_le (W := V)
    ⟨le_sup_right, (Gauge.sup_le_add ..).trans (add_le_of_le_of_nonpos fills (Gauge.eq_zero _ le_sup_left).le), pure⟩
    (fun b => ⟨sup_le ((sends b).hi.trans (comap_mono le_sup_left)) fun v m => mem_sup_right ?_, (sends b).lo⟩) sub into main top comm idem inside last)
  cases b
  · rw [formula_apply]; exact Submodule.le_comap_single_pi G (add_mem (into.1 (sub (m _ trivial))) (sum_mem fun a _ => into.2 a (m _ trivial)))
  exact Submodule.le_comap_single_pi (i := .top) G (into.1 (m _ trivial))

theorem le_nulls (le : .pi .univ G ≤ W.hi) (keeps : Sends W W (p.compLeft _)) (den : Sends W W (formula D B true)) (comm : Commute (formula D B false) (p.compLeft _)) :
    solutions D p B G ⊥ ⊔ G .sub ⊔ W.lo.comap (𝐢 .main) ≤ nulls W D p B := by
  refine sup_le ?_ fun _ m => mem_sup_right (keeps.lo (den.lo m))
  have key {j x} (m : x ∈ G j) {y} (e : 𝐢 .top y = p.compLeft _ (formula D B false (𝐢 j x))) : y ∈ (𝐈).comap (𝐢 .top) :=
    Set.mem_of_eq_of_mem (s := 𝐈) e (keeps_map comm keeps.hi ⟨_, le (Submodule.le_comap_single_pi G m), rfl⟩)
  refine le_trans (b := ((𝐈).comap (𝐢 .top)).comap (p * D)) (sup_le (comap_mono (sup_le (iSup_le fun g => map_le_iff_le_comap.2 fun x m => key m ?_) bot_le)) fun x m => key m ?_)
    fun x m => mem_sup_left (Set.mem_of_eq_of_mem (s := (𝐈).carrier) (y := 𝐢 .top (p (D x))) ?_ m)
  all_goals ext i; cases i <;> simp [formula_apply, Block.send, Pi.single_apply, apply_ite]

structure Reveals (W : Pair (Block α → N) 𝒱) (D p : Module.End 𝒱.R N) (B) (Y U : Submodule 𝒱.R N) (c : N →ₗ[𝒱.R] A) (R T : Pair A 𝒱) (e : ℝ≥0) : Prop where
  close : Close e R T .id
  out : length 𝒱 Y (R.hi.comap c) ≤ e
  onto : length 𝒱 R.hi (Y.map c ⊔ R.lo) ≤ e
  sound : length 𝒱 (Y ⊓ nulls W D p B ⊔ U ⊓ W.lo.comap (𝐢 .main)) (T.lo.comap c) ≤ e
  complete : length 𝒱 (Y ⊓ T.lo.comap c) (nulls W D p B) ≤ e

theorem near_kernels {G O K : Submodule 𝒱.R N} (le : O ≤ K) (fills : length 𝒱 U (G ⊔ O) ≤ η) (sound : length 𝒱 (G ⊓ K ⊔ O) Z ≤ e)
    (complete : length 𝒱 (G ⊓ Z) K ≤ e) : length 𝒱 (U ⊓ K) Z ≤ η + e ∧ length 𝒱 (U ⊓ Z) K ≤ η + e + e := by
  have key {O K Z : Submodule 𝒱.R N} (le : O ≤ K) : length 𝒱 (U ⊓ K) Z ≤ length 𝒱 U (G ⊔ O) + length 𝒱 (G ⊓ K ⊔ O) Z := by
    rw [inf_comm G, inf_sup_assoc_of_le _ le]; exact (length_via (G ⊔ O)).trans (add_le_add (Gauge.mono_left _ inf_le_left) (Gauge.mono_left _ (inf_le_inf_right _ inf_le_right)))
  refine ⟨(key le).trans (add_le_add fills sound), (key (O := O ⊓ Z) inf_le_right).trans (add_le_add
    ((Gauge.triangle ..).trans (add_le_add fills ((Gauge.sup_sup ..).trans ?_))) ((Gauge.sup_le_add ..).trans (by rwa [Gauge.eq_zero _ (inf_le_left.trans le), add_zero])))⟩
  rw [Gauge.self, zero_add, Gauge.self_inf]; exact (Gauge.mono_left _ le_sup_right).trans sound

variable {P P' ι V K Φ : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n L : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {k : f.lines.Fits H H'} [Fintype V] [OpField K] [OpField Φ] [Grand.Variety.Consts K Φ]
  {Λ : Degrees K Φ} {deg : V → Deg H} {h : Deg H'} {F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {ρ : Ray n deg (k.mid h) F} {φ : Φ →+* Module.End 𝒱.R N}
  {ψ : Φ →+* Module.End 𝒱.R (Block α → N)} {M : Sheet A X H 𝒱}

set_option maxHeartbeats 600000 in
theorem codes_of_blocks (fills : length 𝒱 W.hi (.pi .univ G ⊔ W.lo) ≤ η) (eq : ∀ x, ψ x = (φ x).compLeft _) (word : IsWord F ψ W) (le : L ≤ n) (sends : ∀ b, Sends W W (formula D B b))
    (wide : G .main ≤ U ∧ U ≤ W.hi.comap (𝐢 .main)) (fin : length 𝒱 U ⊥ ≠ ∞) (steady : length 𝒱 U (G .main ⊔ W.lo.comap (𝐢 .main)) ≤ η) (vec : V → N →ₗ[𝒱.R] A)
    (acts : ∀ ⦃v w s⦄, s ∈ sectionsOfDegree X H (deg w - deg v) → letI a := φ (F.act v w s); U ≤ U.comap a ∧ Commute D a ∧ (∀ g, Commute (B g) a) ∧ ∀ x, vec w (a x) = M.u s (vec v x))
    (orth : ∀ {t w} (v s x), t ≠ w → vec t (φ (F.act v w s) x) = 0)
    (rows : ∀ j ∈ Icc 1 L, ∃ T, Reveals W D (φ (F.act (ρ.row j) (ρ.row j) 1)) B (G .main) U (vec (ρ.row j)) (M.row (k.mid (j • h))) T e) (ξ) :
    Nonempty (Codes ρ ψ W ∅ ξ L (η + e + e + L * e) 𝐈 (W.hi.map (formula D B true) ⊔ 𝐈) M) := by
  obtain ⟨T, meet⟩ : ∃ T, T = U ⊓ (Icc 1 L).inf fun j : ℕ => (M.row (k.mid (j • h))).hi.comap (vec (ρ.row j)) := ⟨_, rfl⟩
  have mem {x} : x ∈ T ↔ x ∈ U ∧ ∀ j ∈ Icc 1 L, vec (ρ.row (j : ℕ)) x ∈ (M.row (k.mid (j • h))).hi := by rw [meet, Submodule.mem_inf, Submodule.mem_finsetInf]; rfl
  have under : T ≤ U := meet.trans_le inf_le_left
  have most : length 𝒱 (G .main) T ≤ ↑(L * e) := by
    rw [meet]; refine (Gauge.inf_le_add ..).trans ?_
    rw [Gauge.eq_zero _ wide.1, zero_add]; exact (Gauge.finsetInf_le ..).trans ((sum_le_card_nsmul _ _ (e : ℝ≥0∞) fun j m => (rows j m).elim fun _ => (·.out)).trans_eq (by simp))
  clear meet
  have comm {v w s} (m : s ∈ sectionsOfDegree X H (deg w - deg v)) : Commute (formula D B false) ((φ (F.act v w s)).compLeft _) :=
    (Block.sub.commute (acts m).2.1).add_left (.sum_left univ _ _ fun g _ => (Block.rel g).commute ((acts m).2.2.1 g))
  have kernels j (m : j ∈ Icc 1 L) : letI O := nulls W D (φ (F.act (ρ.row (j : ℕ)) (ρ.row j) 1)) B; letI Z := (M.row (k.mid (j • h))).lo.comap (vec (ρ.row j))
      length 𝒱 (T ⊓ O) Z ≤ ↑(η + e + e) ∧ length 𝒱 (T ⊓ Z) O ≤ ↑(η + e + e) := by
    obtain ⟨S, r⟩ := rows j m
    have keeps := eq _ ▸ word.keeps (F.mem (one_sec ρ (deg (ρ.row j))))
    obtain ⟨a, b⟩ := near_kernels (U := U) (η := η) (O := U ⊓ W.lo.comap (𝐢 .main)) (K := nulls W D (φ (F.act (ρ.row j) (ρ.row j) 1)) B)
      (fun _ i => mem_sup_right (keeps.lo ((sends true).lo i.2))) (by rwa [inf_comm, ← sup_inf_assoc_of_le _ wide.1, Gauge.inf_self]) r.sound r.complete
    push_cast
    refine ⟨(length_via (S.lo.comap (vec (ρ.row j)))).trans (add_le_add ((Gauge.mono_left _ (inf_le_inf_right _ under)).trans a) ?_),
      (Gauge.mono_left _ (inf_le_inf under (comap_mono r.close.lo))).trans b⟩
    exact le_trans ((Gauge.map_left ..).ge.trans (Gauge.mono_left _ (by rintro _ ⟨x, i, rfl⟩; exact ⟨(mem.1 i.1.1).2 j m, i.2⟩))) (le_self_add.trans r.close.le)
  refine ⟨T.map (𝐢 .main), Block.main.send D, fun j => vec (ρ.row j) ∘ₗ .proj (φ := fun _ => N) (Block.main : Block α),
    ne_top_of_le_ne_top fin ((Gauge.map_left ..).trans_le (Gauge.mono _ under bot_le)), ⟨sup_le le_sup_right (le_sup_of_le_left (Submodule.map_mono (map_le_iff_le_comap.2 (under.trans wide.2)))),
      sup_le (map_le_iff_le_comap.2 (sends _).hi) (map_le_iff_le_comap.2 (sends _).hi)⟩, fun j m => map_le_iff_le_comap.2 fun _ i => (mem.1 i).2 j m, fun {i j s} a b m => ?_, nofun, ?_,
    fun j m => ?_, fun j m => ?_, fun j m => ?_⟩
  · have at' {j} (m : j ∈ Icc 1 L) := Ray.isAt (k := k) (h := h) ((mem_Icc.1 m).2.trans le)
    have sec := ρ.act_mem (at' a) (at' b) m; have keeps := (word.keeps (F.mem sec)).hi
    obtain ⟨stable, den, -, same⟩ := acts sec
    rw [eq] at keeps ⊢
    refine ⟨map_le_iff_le_comap.2 fun x i => ⟨_, mem.2 ⟨stable (under i), fun t c => ?_⟩, funext fun i => by cases i <;> simp⟩, keeps_map (comm sec) keeps, Block.commute _ den, fun _ => same _⟩
    obtain row | ne := eq_or_ne (ρ.row t) (ρ.row j)
    · rw [← ρ.deg_eq (at' c), row, ρ.deg_eq (at' b), same]; exact (M.sends m).hi ((mem.1 i).2 _ a)
    rw [orth _ _ _ ne]; exact zero_mem _
  · refine le_trans ((Gauge.triangle _ _ (((G .main).map (𝐢 .main)).map (Block.main.send D) ⊔ (𝐈 ⊔ W.lo)) _).trans (add_le_add (?_ : _ ≤ (η : ℝ≥0∞))
      ((length_sup _).trans ((Gauge.map_le ..).trans ((Gauge.map_le ..).trans most))))) (mod_cast add_le_add_left (le_add_right le_self_add) _)
    have key : .pi .univ G ≤ (((G .main).map (𝐢 .main)).map (Block.main.send D)).comap (formula D B true) := fun v m => ⟨_, ⟨_, m .main trivial, rfl⟩, rfl⟩
    refine le_trans (length_image ?_ ?_) fills
    · exact le_sup_of_le_right le_sup_left
    exact sup_le (key.trans (comap_mono le_sup_left)) ((sends true).lo.trans (comap_mono (le_sup_of_le_right le_sup_right)))
  · rw [← Submodule.map_comp]; obtain ⟨S, r⟩ := rows j m
    exact ((Gauge.triangle ..).trans (add_le_add r.onto ((length_sup _).trans ((Gauge.map_le ..).trans most)))).trans (mod_cast add_le_add_left le_add_self _)
  all_goals rw [Submodule.map_inf_eq_map_inf_comap, Gauge.map_left, eq]
  exacts [(kernels j m).1.trans (mod_cast le_self_add), (kernels j m).2.trans (mod_cast le_self_add)]

end FormsAsCovers.Summit.Far.Wide
