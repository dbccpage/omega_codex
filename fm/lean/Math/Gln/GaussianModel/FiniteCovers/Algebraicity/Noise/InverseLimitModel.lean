import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteModelSums
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteQuotients
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.BoxLinearAlgebra

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.BoxModel
open Filter Carrier FinModel.Noise

variable {I : Index} {κ : Type} [Plots I κ] {A A' : Carrier I} {B C : FinAb I} {T : Type*} [Plots I T] {M : BoxModel I κ}
  {t t' : I.K} {N N' : I.Z}

theorem ray_map (α : ∀ i, B i) (w) (f : B.Hom C) : (M.ray α w).map f = M.ray (fun i => f i (α i)) w := M.map_ray f α w

theorem ray_zero {α : ∀ i, B i} (h : ∀ᶠ i in I.𝒰, α i = 0) (w) : M.ray α w = ⊥ :=
  (M.ray_congr w h).trans <| (ray_map α w 0).symm.trans <| le_bot_iff.1 <| map_le_iff.2 (by simp)

theorem ray_add_le (α α' : ∀ i, B i) (w) : M.ray (α + α') w ≤ M.ray α w ⊔ M.ray α' w := by
  have := map_add_le (M.ray (A := B.prod B) (fun i => (α i, α' i)) w) (.fst B B) (.snd B B)
  rwa [ray_map, ray_map, ray_map] at this

theorem ray_le {α α' : ∀ i, B i} (h : ∀ᶠ i in I.𝒰, α' i = N.out i • α i) (le : t + N.size ≤ t') : M.ray α' t ≤ M.ray α t' :=
  M.ray_congr t h ▸ M.ray_smul α le

theorem ray_mono (α : ∀ i, B i) (le : t ≤ t') : M.ray α t ≤ M.ray α t' :=
  ray_le (N := 1) ((Index.Z.out_one I).mono fun i h => by simp [h]) (by simpa)

theorem ray_inj {α : ∀ i, B i} {f : B.Hom C} (h : ∀ i, addOrderOf (α i) = N'.nat i)
    (k : ∀ᶠ i in I.𝒰, addOrderOf (f i (α i)) = N.nat i) (le : N.size ≤ N'.size) : ∀ x ∈ M.ray α N.size, f.app x = 0 → x = 0 :=
  inj_iff_dim.2 fun c => by
    rw [ray_map, M.dim_ray c N.size_nonneg (N.is_log_nat.congr (k.mono fun i k => by rw [k])),
      M.dim_ray c N.size_nonneg (N'.is_log_nat.congr (by simp [h])), min_self, min_eq_left le]

theorem internal_ray {α : T → ∀ i, B i} {w : T → I.K} (h : Indexed α) (k : Internal w) : Internal fun x => M.ray (α x) (w x) :=
  .of_seq fun _ p => M.plot_ray (h.comp p) (k.comp p)

variable (M) in
def finBox (w : A.Widths) (t : I.K) (π : A.To B) : M.Noise B :=
  lub (.range fun j : ∀ i, Option (A.J i) => M.ray (fun i => π i (A.unit i (j i))) (w.val j + t))

theorem finBox_spec (w : A.Widths) {t : T → I.K} {π : T → A.To B} (h : Internal t) (k : Indexed π) :
    (Internal fun x => M.finBox w (t x) (π x)) ∧
      ∀ x Z, M.finBox w (t x) (π x) ≤ Z ↔ ∀ j, M.ray (fun i => π x i (A.unit i (j i))) (w.val j + t x) ≤ Z :=
  lub_range A.tame <| internal_ray ((k.comp internal_id.fst).map₂ internal_id.snd.indexed fun i π j => π (A.unit i j))
    (((internal_id.snd.indexed.map fun i j => j.elim 0 (w.out i)).internal_of_is fun x => w.is_val x.2).add (h.comp internal_id.fst))

variable {w : A.Widths} {π : A.To B} {π' : A.To C} {g : B.Hom C}

theorem finBox_le_iff {Z} : M.finBox w t π ≤ Z ↔ ∀ j, M.ray (fun i => π i (A.unit i (j i))) (w.val j + t) ≤ Z :=
  (finBox_spec w internal_id (indexed_const π)).2 t Z

theorem ray_le_finBox (j) : M.ray (fun i => π i (A.unit i (j i))) (w.val j + t) ≤ M.finBox w t π := finBox_le_iff.1 le_rfl j

theorem val_zero (j) : (0 : A.Widths).val j = 0 := (Widths.is_val 0 j).unique I.is_zero (.of_forall fun i => by cases j i <;> rfl)

theorem finBox_mono (le : t ≤ t') : M.finBox w t π ≤ M.finBox w t' π :=
  finBox_le_iff.2 fun j => (ray_mono _ (by linarith)).trans (ray_le_finBox j)

theorem finBox_le_zero (w : A.Widths) : ∃ s, ∀ {B} (π : A.To B) t, M.finBox w t π ≤ M.finBox 0 (s + t) π := by
  obtain ⟨r, h, le⟩ := w.tame
  refine ⟨|I.st r|, fun π t => finBox_le_iff.2 fun j => (ray_mono _ ?_).trans (ray_le_finBox j)⟩
  simpa [val_zero] using (w.is_val j).le h.is.abs <| .of_forall fun i => by
    cases j i; exacts [abs_nonneg _, (le_of_abs_le (le i _)).trans (le_abs_self _)]

theorem map_finBox (h : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) : (M.finBox w t π).map g = M.finBox w t π' := by
  have e (j : ∀ i, Option (A.J i)) := (ray_map (fun i => π i (A.unit i (j i))) (w.val j + t) g).trans (M.ray_congr _ (h.mono fun _ h => h _))
  refine le_antisymm (map_le_iff.2 fun x m => ?_) (finBox_le_iff.2 fun j => e j ▸ map_mono (ray_le_finBox j))
  exact (FinModel.Noise.mem_pull.1 <| finBox_le_iff.2 (fun j y m => FinModel.Noise.mem_pull.2
    ⟨ray_le_finBox j m, ray_le_finBox j (e j ▸ app_mem_map g m)⟩) m).2

theorem ray_le_finBox' {a : ∀ i, A i} {s : I.K}
    (h : ∀ l : ∀ i, Option (A.J i), ∃ N : I.Z, N.size ≤ s ∧ ∀ᶠ i in I.𝒰, N.out i = (l i).elim 0 (A.coord i (a i))) :
    M.ray (fun i => π i (a i)) t ≤ M.finBox 0 (t + s) π := by
  refine le_of_eq_of_le (M.ray_congr t (.of_forall fun i => by rw [← map_sum, A.sum_unit])) <|
    apply_sum_le (H := B) A.tame (M.ray · t) (internal_ray indexed_id (internal_const t)) (ray_add_le · · t)
    (a := fun i j => π i (A.coord i (a i) j • A.unit i (some j))) fun l => ?_
  obtain ⟨N, le, e⟩ := h l
  exact (ray_le (N := N) (e.mono fun i e => by rw [e]; cases l i <;> simp) (by simpa [val_zero])).trans (ray_le_finBox l)

theorem finBox_comp {J} {f : I.Seq J → A'.Hom A} (h : Internal f) :
    ∃ s, ∀ j {B} (π : A.To B) t, M.finBox 0 t (fun i => (π i).comp ((f j).out i)) ≤ M.finBox 0 (t + s) π :=
  (Hom.exists_bound h).imp fun s h j _ π t => finBox_le_iff.2 fun k => by rw [val_zero, zero_add]; exact ray_le_finBox' (h j k)

theorem finBox_comp' (f : A'.Hom A) : ∃ s, ∀ {B} (π : A.To B) t, M.finBox 0 t (fun i => (π i).comp (f.out i)) ≤ M.finBox 0 (t + s) π :=
  (finBox_comp (J := fun _ => Unit) (internal_const f)).imp fun _ h => h fun _ => ()

theorem finBox_proj (j) (π : (int I).To B) :
    M.finBox w t (fun i => (π i).comp ((Hom.proj A j).out i)) ≤ M.ray (fun i => π i 1) (w.val j + t) := finBox_le_iff.2 fun k => by
  obtain e | e := I.𝒰.em fun i => k i = j i ∧ j i ≠ none
  · rw [(w.is_val k).unique (w.is_val j) (e.mono fun i e => by rw [e.1])]
    refine (M.ray_congr _ (e.mono fun i e => congrArg (π i) ?_)).le
    obtain ⟨l, h⟩ := Option.ne_none_iff_exists'.1 e.2
    simp [Hom.proj_out, e.1, h, coord_unit]
  · refine (ray_zero (e.mono fun i e => (congrArg (π i) ?_).trans (map_zero _)) _).trans_le bot_le
    cases h : j i <;> simp_all [Hom.proj_out, coord_unit]

theorem finBox_int (π : (int I).To B) : M.finBox 0 t π = M.ray (fun i => π i 1) t := by
  have e (i) : (int I).unit i (some ()) = 1 := ((int I).coord_unit i _ ()).trans (ite_eq_left rfl)
  exact le_antisymm ((finBox_proj (A := int I) (fun _ => some ()) π).trans (ray_mono _ (by simp [val_zero])))
    (by simpa only [e, val_zero, zero_add] using ray_le_finBox (M := M) (w := 0) (t := t) (π := π) fun _ => some ())

open Classical in
def _root_.FiniteCoverTheory.DivisibilityMarkings.Carrier.axis (A : Carrier I) (N : I.Z) (j : ∀ i, Option (A.J i)) : (A.mod N).Hom (A.mod N) :=
  fun i => (j i).elim 0 fun k => (AddMonoidHom.single _ k).comp (Pi.evalAddMonoidHom _ k)

theorem mem_of_axis {Z V : M.Noise (A.mod N)} {z} (m : z ∈ V) (h : ∀ j, (A.axis N j).app z ∈ Z) : z ∈ Z := by
  classical
  have := FinModel.Noise.sum_mem A.tame m h
  rwa [FinAb.Hom.app_congr (g := .id _) (.of_forall fun i a => by simp [Finset.univ_sum_single]), FinAb.Hom.id_app] at this

theorem le_finBox_iff {Z : M.Noise (A.mod N)} :
    Z ≤ M.finBox w t (A.red N) ↔ ∀ j, Z.map (A.axis N j) ≤ M.ray (fun i => A.red N i (A.unit i (j i))) (w.val j + t) := by
  refine ⟨fun le j => (FinModel.Noise.map_mono le).trans <| (map_finBox (.of_forall fun i a => funext fun k => ?_)).trans_le <|
    (finBox_proj j fun i => zmultiplesHom _ (A.red N i (A.unit i (j i)))).trans_eq (by simp),
    fun h z m => mem_of_axis m fun j => ray_le_finBox j (h j (app_mem_map _ m))⟩
  change _ = (Hom.proj A j).out i a • (A.coord i (A.unit i (j i)) k : ZMod (N.nat i))
  rw [Hom.proj_out, coord_unit, axis]
  rcases j i with _ | l
  · exact (zero_zsmul _).symm
  · obtain rfl | ne := eq_or_ne l k <;> simp [red, *]

theorem finBox_inj (h : A.Separates (fun i => (g i).comp (π i)) t) {z} (m : z ∈ M.finBox 0 t π) (e : g.app z = 0) : z = 0 := by
  classical
  obtain ⟨N, ne, le, h⟩ := h
  have ne' := mul_ne_zero ne B.order_ne_zero
  obtain ⟨f, hf⟩ : ∃ f : (A.mod (N * B.order)).Hom B, ∀ᶠ i in I.𝒰, ∀ a, f i (A.red _ i a) = π i a :=
    ⟨_, induced_red ne' (dvd_mul_left _ _) π⟩
  have d := dvd_mul_right N B.order
  generalize N * B.order = N' at ne' f hf d
  replace m := FinModel.Noise.mem_map.1 ((map_finBox hf).ge m)
  obtain ⟨z, m, rfl⟩ := m
  let c (N : I.Z) : (int I).To (.residues N) := fun i => Int.castAddHom _
  have hc {N : I.Z} (ne : N ≠ 0) : ∀ᶠ i in I.𝒰, ∀ a, c N i a = 0 ↔ N.out i ∣ a :=
    (N.nat_eq ne).mono fun i e a => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans (e ▸ Int.natAbs_dvd)
  obtain ⟨r, hr⟩ := exists_factor (π := c N') (π' := c N) (.of_forall fun i => ZMod.intCast_surjective) <| by
    filter_upwards [hc ne, hc ne', Index.Z.dvd_iff_out.1 d] with i a b d x e using (a x).2 (d.trans ((b x).1 e))
  suffices z = 0 by simp [this]
  refine FinModel.Noise.mem_bot.1 (mem_of_axis m fun j => FinModel.Noise.mem_bot.2 ?_)
  let p : (A.mod N').Hom (.residues N') := fun i => (j i).elim 0 (Pi.evalAddMonoidHom fun _ => ZMod (N'.nat i))
  have hp (i a) : p i (A.red N' i a) = c N' i ((Hom.proj A j).out i a) := by
    simp only [p, Hom.proj_out]; cases j i; exacts [(map_zero _).symm, rfl]
  refine M.app_eq_zero (f := p) m (ray_inj (f := r) (α := fun i => c N' i 1) (by simp [c]) (hr.mono fun i h => by rw [h]; simp [c])
    (Index.Z.size_le_of_dvd d ne') _ ?_ ?_) (.of_forall fun i a => by simp only [p, axis]; cases j i <;> simp)
  · exact ray_mono _ (by simpa [val_zero]) (finBox_proj j (c N') ((map_finBox (.of_forall hp)).le (app_mem_map p m)))
  · refine (FinAb.Hom.comp_app r p z).symm.trans (M.app_eq_zero m ((FinAb.Hom.comp_app g f z).trans e) ?_)
    filter_upwards [h, hf, hr, hc ne] with i h hf hr hc a e
    obtain ⟨a, rfl⟩ := A.red_surjective N' i a
    obtain ⟨b, rfl⟩ := h a ((congrArg (g i) (hf a)).symm.trans e)
    exact (congrArg (r i) (hp i _)).trans ((hr _).trans ((hc _).2 ⟨_, map_zsmul _ _ _⟩))

variable (M) in
def limit (A : Carrier I) : AddSubgroup (∀ B, A.To B → M.E B) where
  carrier := {x | (∀ {B C : FinAb I} {π π'} {g : B.Hom C}, (∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) → g.app (x B π) = x C π') ∧
    ∃ t, ∀ B π, x B π ∈ M.finBox 0 t π}
  zero_mem' := ⟨by simp, 0, fun _ _ => zero_mem _⟩
  add_mem' := fun ⟨h, s, a⟩ ⟨k, t, b⟩ => ⟨fun e => by simp [h e, k e], max s t,
    fun B π => add_mem (finBox_mono (le_max_left ..) (a B π)) (finBox_mono (le_max_right ..) (b B π))⟩
  neg_mem' := fun ⟨h, t, a⟩ => ⟨fun e => by simp [h e], t, fun B π => neg_mem (a B π)⟩

abbrev both (π : A.To B) (π' : A.To C) : A.To (B.prod C) := fun i => (π i).prod (π' i)

theorem both_fst (π : A.To B) (π' : A.To C) : ∀ᶠ i in I.𝒰, ∀ a, FinAb.Hom.fst B C i (both π π' i a) = π i a := .of_forall fun _ _ => rfl
theorem both_snd (π : A.To B) (π' : A.To C) : ∀ᶠ i in I.𝒰, ∀ a, FinAb.Hom.snd B C i (both π π' i a) = π' i a := .of_forall fun _ _ => rfl

theorem limit_congr (x : M.limit A) {π π' : A.To B} (h : ∀ᶠ i in I.𝒰, ∀ a, π i a = π' i a) : x.1 B π = x.1 B π' :=
  (FinAb.Hom.id_app _).symm.trans (x.2.1 h)

theorem limit_add (x : M.limit A) (π π' : A.To B) : x.1 B (π + π') = x.1 B π + x.1 B π' := by
  rw [← x.2.1 (both_fst π π'), ← x.2.1 (both_snd π π'), ← FinAb.Hom.add_app]
  exact (x.2.1 (.of_forall fun _ _ => rfl)).symm

theorem limit_eq_zero {x : M.limit A} (m : ∀ B π, x.1 B π ∈ M.finBox 0 t π) (h : A.Separates π t) (e : x.1 B π = 0) : x = 0 := by
  ext C π'
  rw [← x.2.1 (both_snd π π'), finBox_inj (g := .fst B C) (π := both π π') h (m _ _) ((x.2.1 (both_fst π π')).trans e)]
  simp

theorem limit_sum_mem {J : I → Type} [∀ i, Fintype (J i)] (few : I.Tame fun i => Fintype.card (J i)) (x : M.limit A)
    (ρ : ∀ i, J i → A i →+ B i) {Z : M.Noise B} (e : ∀ i a, ∑ j, ρ i j a = π i a)
    (h : ∀ j : ∀ i, Option (J i), x.1 B (fun i => (j i).elim 0 (ρ i)) ∈ Z) : x.1 B π ∈ Z := by
  have k : ∀ᶠ i in I.𝒰, ∀ (π : A i →+ B i) a, induced (A.red B.order i) π (A.red B.order i a) = π a :=
    Index.eventually_forall.2 (induced_red B.order_ne_zero dvd_rfl)
  rw [← x.2.1 (π := A.red B.order) (g := fun i => ∑ j, induced (A.red _ i) (ρ i j))
    (k.mono fun i k a => by simp only [AddMonoidHom.finsetSum_apply, k, e])]
  refine FinModel.Noise.sum_mem few (x.2.2.choose_spec _ _) fun j => ?_
  rw [x.2.1 (π' := fun i => (j i).elim 0 (ρ i)) (k.mono fun i k a => by cases j i; exacts [rfl, k _ a])]
  exact h j

variable (M) in
def elements : Elements I where
  E A := M.limit A
  hom f := .mk' (fun x => ⟨fun B π => x.1 B fun i => (π i).comp (f.out i), fun e => x.2.1 (e.mono fun _ e _ => e _),
    let ⟨t, m⟩ := x.2.2; let ⟨_, h⟩ := finBox_comp' (M := M) f; ⟨_, fun B π => h π t (m B _)⟩⟩) fun _ _ => rfl
  hom_id _ := rfl
  hom_comp _ _ _ := rfl
  hom_add f g x := Subtype.ext <| funext₂ fun _ π => (limit_congr x (.of_forall fun i _ => map_add (π i) _ _)).trans (limit_add x _ _)
  hom_congr h := AddMonoidHom.ext fun x => Subtype.ext <| funext₂ fun _ _ => limit_congr x (h.mono fun i h a => by rw [h])

variable (M) in
structure Sub (A : Carrier I) where
  sub : AddSubgroup (M.limit A)
  im {B : FinAb I} : A.To B → M.Noise B
  mem_im {B : FinAb I} {π : A.To B} {z} : z ∈ im π ↔ ∃ x ∈ sub, x.1 B π = z
  bound : ∃ t, ∀ {B} (π : A.To B), im π ≤ M.finBox 0 t π

namespace Sub
variable (Y Z : M.Sub A)

theorem ev_mem {Y : M.Sub A} {x} (h : x ∈ Y.sub) (π : A.To B) : x.1 B π ∈ Y.im π := Y.mem_im.2 ⟨x, h, rfl⟩

theorem map_im (h : ∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) : (Y.im π).map g = Y.im π' := by
  ext z
  simp only [FinModel.Noise.mem_map, Y.mem_im, exists_exists_and_eq_and, fun x : M.limit A => x.2.1 h]

theorem mem_of_separates {x : M.limit A} (m : ∀ B π, x.1 B π ∈ M.finBox 0 t π) (le : ∀ {B} (π : A.To B), Y.im π ≤ M.finBox 0 t' π)
    (h : A.Separates π (max t t')) (k : x.1 B π ∈ Y.im π) : x ∈ Y.sub := by
  obtain ⟨y, hy, e⟩ := Y.mem_im.1 k
  rwa [sub_eq_zero.1 <| limit_eq_zero (x := x - y) (fun B π => sub_mem (finBox_mono (le_max_left ..) (m B π))
    (finBox_mono (le_max_right ..) (le π (ev_mem hy π)))) h (sub_eq_zero.2 e.symm)]

theorem mem_iff {x} : x ∈ Y.sub ↔ ∀ B π, x.1 B π ∈ Y.im π :=
  ⟨fun h _ => ev_mem h, fun h => let ⟨t, m⟩ := x.2.2; let ⟨t', le⟩ := Y.bound
    let ⟨_, _, k⟩ := A.exists_separates (max t t'); Y.mem_of_separates m le k (h _ _)⟩

def of (Y : ∀ {B}, A.To B → M.Noise B)
    (map : ∀ {B C : FinAb I} {π π'} {g : B.Hom C}, (∀ᶠ i in I.𝒰, ∀ a, g i (π i a) = π' i a) → (Y π).map g = Y π')
    (bound : ∃ t, ∀ {B} (π : A.To B), Y π ≤ M.finBox 0 t π) : M.Sub A where
  sub :=
    { carrier := {x | ∀ B π, x.1 B π ∈ Y π}
      zero_mem' _ _ := zero_mem _
      add_mem' h k B π := add_mem (h B π) (k B π)
      neg_mem' h B π := neg_mem (h B π) }
  im := Y
  bound := bound
  mem_im {B π z} := by
    refine ⟨fun m => ?_, fun ⟨x, h, e⟩ => e ▸ h B π⟩
    obtain ⟨t, le⟩ := bound
    obtain ⟨D, ρ, f, h, hf⟩ : ∃ (D : FinAb I) (ρ : A.To D) (f : D.Hom B), A.Separates ρ t ∧ ∀ᶠ i in I.𝒰, ∀ a, f i (ρ i a) = π i a :=
      let ⟨_, ρ, h⟩ := A.exists_separates t; ⟨_, both π ρ, _, h.mono le_rfl (.of_forall fun _ _ => congrArg Prod.snd), both_fst π ρ⟩
    replace m := FinModel.Noise.mem_map.1 ((map hf).ge m)
    obtain ⟨z, m, rfl⟩ := m
    have ex (C) (π : A.To C) : ∃ x, FinElements.pair z x ∈ Y (both ρ π) := by
      obtain ⟨u, k, rfl⟩ := FinModel.Noise.mem_map.1 ((map (both_fst ρ π)).ge m)
      exact ⟨_, (FinElements.pair_eta u).symm ▸ k⟩
    choose x hx using ex
    have unique {C} {π : A.To C} {y} (k : FinElements.pair z y ∈ Y (both ρ π)) : y = x C π := by
      simpa [sub_eq_zero] using finBox_inj (g := .fst D C) (π := both ρ π) h (le _ (sub_mem k (hx C π))) (by simp)
    have mem (C π) : x C π ∈ Y π := by simpa using (map (both_snd ρ π)).le (app_mem_map _ (hx C π))
    refine ⟨⟨x, fun {B C π π' g} e => unique ?_, t, fun C π => le π (mem C π)⟩, mem, (unique ?_).symm⟩
    · simpa using (map (π := both ρ π) (π' := both ρ π') (g := .prod (.fst D B) (g.comp (.snd D B)))
        (e.mono fun _ e a => Prod.ext rfl (e a))).le (app_mem_map _ (hx B π))
    · simpa using (map (π' := both ρ π) (g := .prod (.id D) f) (hf.mono fun _ e a => Prod.ext rfl (e a))).le (app_mem_map _ m)

def sup : M.Sub A where
  sub := Y.sub ⊔ Z.sub
  im π := Y.im π ⊔ Z.im π
  mem_im := by
    simp only [FinModel.Noise.mem_sup, mem_im, AddSubgroup.mem_sup, exists_exists_and_eq_and]
    exact fun {_ _ _} => ⟨fun ⟨y, a, z, b, e⟩ => ⟨_, ⟨y, a, z, b, rfl⟩, e⟩, fun ⟨_, ⟨y, a, z, b, rfl⟩, e⟩ => ⟨y, a, z, b, e⟩⟩
  bound := let ⟨s, a⟩ := Y.bound; let ⟨t, b⟩ := Z.bound
    ⟨max s t, fun π => sup_le ((a π).trans (finBox_mono (le_max_left ..))) ((b π).trans (finBox_mono (le_max_right ..)))⟩

def map (f : A.Hom A') : M.Sub A' where
  sub := Y.sub.map (M.elements.hom f)
  im π := Y.im fun i => (π i).comp (f.out i)
  mem_im := Y.mem_im.trans ⟨fun ⟨x, m, e⟩ => ⟨_, ⟨x, m, rfl⟩, e⟩, fun ⟨_, ⟨x, m, rfl⟩, e⟩ => ⟨x, m, e⟩⟩
  bound := let ⟨t, a⟩ := Y.bound; let ⟨_, h⟩ := finBox_comp' (M := M) f; ⟨_, fun π => (a _).trans (h π t)⟩

def lift (ρ : A.To C) (Z : M.Noise C) : M.Sub A where
  sub :=
    { carrier := {x | x ∈ Y.sub ∧ x.1 C ρ ∈ Z}
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' h k := ⟨add_mem h.1 k.1, add_mem h.2 k.2⟩
      neg_mem' h := ⟨neg_mem h.1, neg_mem h.2⟩ }
  im π := ((Y.im (both π ρ)).pull (.snd _ _) Z).map (.fst _ _)
  mem_im {B π z} := by
    simp only [FinModel.Noise.mem_map, FinModel.Noise.mem_pull, mem_im, and_assoc, exists_exists_and_eq_and,
      fun x : M.limit A => x.2.1 (both_fst π ρ), fun x : M.limit A => x.2.1 (both_snd π ρ)]
    exact exists_congr fun _ => and_assoc.symm
  bound := Y.bound.imp fun _ h _ π =>
    (FinModel.Noise.map_mono fun _ m => (FinModel.Noise.mem_pull.1 m).1).trans ((Y.map_im (both_fst π ρ)).trans_le (h π))

instance : SetLike (M.Sub A) (M.elements.E A) where
  coe Y := (Y.sub : Set (M.limit A))
  coe_injective := fun ⟨X, a, h, _⟩ ⟨X', b, k, _⟩ e => by
    obtain rfl : X = X' := SetLike.coe_injective e
    congr
    exact funext₂ fun _ _ => SetLike.ext fun _ => h.trans k.symm

instance : AddSubgroupClass (M.Sub A) (M.elements.E A) where
  zero_mem Y := Y.sub.zero_mem
  add_mem {Y} := Y.sub.add_mem
  neg_mem {Y} := Y.sub.neg_mem

instance : Plots I (M.Sub A) where
  IsPlot Y := (∃ t, ∀ j {B} (π : A.To B), (Y j).im π ≤ M.finBox 0 t π) ∧ ∀ {B} (π : A.To B), Internal fun j => (Y j).im π
  const Y := ⟨Y.bound.imp fun _ h _ => h, fun _ => internal_const _⟩
  comp {_ _ _ q} φ e h := ⟨h.1.imp fun _ h _ => h _, fun π => (h.2 π).comp (f := q) ((indexed_id.map φ).congr e).internal⟩

theorem internal_im {Y : T → M.Sub A} {π : T → A.To B} (h : Internal Y) (k : Indexed π) : Internal fun x => (Y x).im (π x) :=
  (Internal.fin_map' (Y := fun x => (Y x).im (A.red B.order)) (.of_seq fun _ p => (h.comp p).isPlot.2 _)
    (k.map fun i => induced (A.red _ i))).congr fun x => map_im _ (induced_red B.order_ne_zero dvd_rfl (π x))

theorem internal_sup {Y Z : T → M.Sub A} (h : Internal Y) (k : Internal Z) : Internal fun x => (Y x).sup (Z x) := ⟨fun p =>
  let ⟨⟨s, a⟩, h⟩ := h.plot p; let ⟨⟨t, b⟩, k⟩ := k.plot p
  ⟨⟨max s t, fun j _ π => sup_le ((a j π).trans (finBox_mono (le_max_left ..))) ((b j π).trans (finBox_mono (le_max_right ..)))⟩,
    fun π => (h π).fin_sup (k π)⟩⟩

theorem internal_map {Y : T → M.Sub A} {f : T → A.Hom A'} (h : Internal Y) (k : Internal f) : Internal fun x => (Y x).map (f x) := ⟨fun p =>
  let ⟨t, a⟩ := (h.plot p).1; let ⟨_, b⟩ := finBox_comp (M := M) (k.comp p.internal)
  ⟨⟨_, fun j _ π => (a j _).trans (b j π t)⟩, fun π =>
    ((internal_im h (Indexed.map (f := fun x => (f x).out) ⟨k.plot⟩ fun i => (π i).comp)).comp p.internal :)⟩⟩

theorem internal_lift {Y : T → M.Sub A} {Z : T → M.Noise C} (ρ : A.To C) (h : Internal Y) (k : Internal Z) :
    Internal fun x => (Y x).lift ρ (Z x) := ⟨fun p =>
  ⟨(h.plot p).1.imp fun _ h j _ π _ m => let ⟨_, m, e⟩ := (mem_im _).1 m; e ▸ h j π (ev_mem m.1 π),
    fun _ => (((h.plot p).2 _).fin_pull _ (k.comp p.internal)).fin_map _⟩⟩

theorem exists_pull {J} {f : I.Seq J → A.Hom A'} {Y : I.Seq J → M.Sub A} {Z : I.Seq J → M.Sub A'} (hf : Internal f) (h : Internal Y)
    (k : Internal Z) : ∃ V : I.Seq J → M.Sub A, Internal V ∧ ∀ j x, x ∈ V j ↔ x ∈ Y j ∧ M.elements.hom (f j) x ∈ Z j := by
  obtain ⟨⟨s, a⟩, t, b⟩ := And.intro (internal_map h hf).isPlot.1 k.isPlot.1
  obtain ⟨C, ρ, sep⟩ := A'.exists_separates (max s t)
  let g (j) : (A.mod C.order).Hom C := fun i => induced (A.red _ i) ((ρ i).comp ((f j).out i))
  refine ⟨_, internal_lift (A.red C.order) h ((h.isPlot.2 (A.red C.order)).fin_pull' (f := g)
    (Indexed.map (f := fun x => (f x).out) ⟨hf.plot⟩ fun i f => induced (A.red C.order i) ((ρ i).comp f)) (k.isPlot.2 ρ)),
    fun j (x : M.limit A) => and_congr_right fun m => FinModel.Noise.mem_pull.trans ?_⟩
  rw [x.2.1 (induced_red C.order_ne_zero dvd_rfl _)]
  exact ⟨fun e => (Z j).mem_of_separates (fun _ π => a j π (ev_mem m _)) (b j) sep e.2, fun e => ⟨ev_mem m _, ev_mem e ρ⟩⟩

theorem exists_pull' (f : A.Hom A') (Z : M.Sub A') : ∃ V : M.Sub A, ∀ x, x ∈ V ↔ x ∈ Y ∧ M.elements.hom f x ∈ Z :=
  let ⟨_, _, h⟩ := exists_pull (J := fun _ => Unit) (internal_const f) (internal_const Y) (internal_const Z); ⟨_, h fun _ => ()⟩

variable (M) in
def box (w : A.Widths) (t : I.K) : M.Sub A := .of (M.finBox w t) map_finBox (let ⟨_, h⟩ := finBox_le_zero (M := M) w; ⟨_, fun π => h π t⟩)

theorem internal_box (w : A.Widths) : Internal (box M w) := ⟨fun {J t} p => by
  refine ⟨?_, fun π => (finBox_spec w p.internal (indexed_const π)).1⟩
  obtain ⟨⟨s, h⟩, r, e⟩ := And.intro (finBox_le_zero (M := M) w) p
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (I.Seq J)
  · simp
  have (i : I) : Nonempty (J i) := ⟨j i⟩
  obtain ⟨b, hb, -, le⟩ := Index.tame_uniform (e := r) fun j => (e j).tame
  exact ⟨_, fun j _ π => (finBox_mono ((e j).le hb.is (le.mono fun _ h => le_of_abs_le (h _)))).trans (h π _)⟩⟩

theorem mem_of_proj (x : M.limit A)
    (h : ∀ j B (π : A.To B), (x.1 B fun i => (zmultiplesHom _ (π i (A.unit i (j i)))).comp ((Hom.proj A j).out i)) ∈ Y.im π) : x ∈ Y.sub := by
  refine Y.mem_iff.2 fun B π => limit_sum_mem A.tame x
    (fun i j => .mk' (fun a => A.coord i a j • π i (A.unit i (some j))) (by simp [add_zsmul]))
    (fun i a => by simpa using congrArg (π i) (A.sum_unit i a)) fun j => ?_
  convert h j B π using 1
  exact limit_congr x (.of_forall fun i a => by rw [AddMonoidHom.comp_apply, Hom.proj_out]; cases j i <;> simp)

theorem mem_β {x : M.limit (int I)} : x ∈ (box M 0 t).sub ↔ ∀ B π, x.1 B π ∈ M.ray (fun i => π i 1) t :=
  forall₂_congr fun _ π => SetLike.ext_iff.1 (finBox_int π) _

theorem mem_box {x : M.limit A} : x ∈ (box M w t).sub ↔ ∀ j, M.elements.hom (.proj A j) x ∈ box M 0 (w.val j + t) :=
  ⟨fun h j => mem_β.2 fun _ π => finBox_proj j π (h _ _), fun h => mem_of_proj _ x fun j B π => ray_le_finBox j <| by
    exact (M.ray_congr _ (.of_forall fun i => one_zsmul (π i (A.unit i (j i))))).le
      (mem_β.1 (h j) B fun i => zmultiplesHom _ (π i (A.unit i (j i))))⟩

theorem exists_iSup (n : I.N) (Y : I.N → M.Sub A) :
    ∃ V : M.Sub A, Internal Y → ∀ {B} (π : A.To B), V.im π = lub ((fun j => (Y j).im π) '' .Iio n) := by
  by_cases h : Internal Y
  swap
  · exact ⟨Y 0, h.elim⟩
  have le {B} (π : A.To B) := (lub_lt n (Y := fun (_ : I.N) j => (Y j).im π) (internal_im (h.comp internal_id.snd) (indexed_const π))).2 0
  refine ⟨.of (fun π => lub ((fun j => (Y j).im π) '' .Iio n)) (fun {B C π π' g} e => le_antisymm (map_le_iff.2 fun x m => ?_) ?_) ?_,
    fun _ _ _ => rfl⟩
  · exact (FinModel.Noise.mem_pull.1 <| (le π _).2 (fun j lt y m => FinModel.Noise.mem_pull.2
      ⟨(le π _).1 le_rfl j lt m, (le π' _).1 le_rfl j lt (((Y j).map_im e).le (app_mem_map g m))⟩) m).2
  · exact (le π' _).2 fun j lt => ((Y j).map_im e).ge.trans (map_mono ((le π _).1 le_rfl j lt))
  · exact (h.comp (indexed_id.capped n)).isPlot.1.imp fun t b _ π => (le π _).2 fun j lt => Index.N.capped_out lt ▸ b j.out π

def iSup (n : I.N) (Y : I.N → M.Sub A) : M.Sub A := (exists_iSup n Y).choose

theorem im_iSup_le {n} {Y : I.N → M.Sub A} (h : Internal Y) {Z} : (iSup n Y).im π ≤ Z ↔ ∀ j < n, (Y j).im π ≤ Z := by
  rw [iSup, (exists_iSup n Y).choose_spec h]
  exact (lub_lt n (Y := fun (_ : I.N) j => (Y j).im π) (internal_im (h.comp internal_id.snd) (indexed_const π))).2 0 Z

theorem subset_iff : (∀ x ∈ Y, x ∈ Z) ↔ ∀ B (π : A.To B), Y.im π ≤ Z.im π :=
  ⟨fun h _ π _ m => let ⟨x, m, e⟩ := Y.mem_im.1 m; e ▸ ev_mem (h x m) π, fun h _ m => Z.mem_iff.2 fun B π => h B π (ev_mem m π)⟩

theorem mem_pi {n} {Y : I.N → M.Sub A} {x : M.limit (A.pow n)} (h : Internal Y) (k : ∀ j < n, M.elements.hom (.eval A n j) x ∈ Y j) :
    x ∈ (iSup n fun j => (Y j).map (.single A n j)).sub := by
  refine (mem_iff _).2 fun B π => limit_sum_mem (J := fun i => Fin (n.out i)) (by simpa using n.is_out.tame) x
    (fun i l => (π i).comp ((AddMonoidHom.single _ l).comp (Pi.evalAddMonoidHom _ l)))
    (fun i a => (map_sum (π i) _ _).symm.trans (congrArg (π i) (Finset.univ_sum_single a))) fun l => ?_
  obtain ⟨j, e⟩ : ∃ j : I.N, ∀ᶠ i in I.𝒰, j.out i = min ((l i).elim (n.out i) (·.1)) (n.out i) := ⟨n.capped _, Index.N.out_mk _⟩
  obtain lt | ge := lt_or_ge j n
  · convert (im_iSup_le (internal_map h internal_id.hom_single)).1 le_rfl j lt
      (ev_mem (k j lt) fun i => (π i).comp ((Hom.single A n j).out i)) using 1
    exact limit_congr x (e.mono fun i e a => by cases h : l i <;> simp [Hom.eval, Hom.single, e, h])
  · rw [← x.2.1 (π := π) (g := 0) ((e.and (Index.N.le_iff_out.1 ge)).mono fun i ⟨e, ge⟩ a => by
      cases h : l i; exacts [rfl, by simp [h] at e; omega])]
    simp

theorem internal_iSup {J} (n) {Y : I.Seq J → I.N → M.Sub A} (h : Internal fun x : I.Seq J × I.N => Y x.1 x.2) :
    IsPlot fun j => iSup n (Y j) := by
  have k (s) : Internal (Y s) := h.comp₂ (internal_const s) internal_id
  exact ⟨(h.comp (n.internal_pairs J)).isPlot.1.imp fun t b s _ π => (im_iSup_le (k s)).2 fun j lt =>
    Index.N.capped_out lt ▸ b (fun i => (s i, j.out i)) π, fun π => (lub_lt n (Y := fun s j => (Y s j).im π)
      (internal_im h (indexed_const π))).1.congr fun s => ((exists_iSup n (Y s)).choose_spec (k s) π).symm⟩

end Sub

theorem limit_smul_eq_zero {x : M.elements.E A} (ne : N ≠ 0) (h : N • x = 0) : x = 0 := by
  obtain ⟨t, m⟩ := x.2.2
  obtain ⟨N', ne', le⟩ := Index.Z.exists_long t
  refine limit_eq_zero m ⟨N', ne', le, ?_⟩ (congrArg (·.1 _ (A.red (N * N'))) h)
  filter_upwards [A.red_eq_zero (mul_ne_zero ne ne'), N.out_mul N', Index.Z.ne_zero_iff.1 ne] with i h e ne a k
  obtain ⟨b, (k : N.out i • a = _)⟩ := (h _).1 k
  exact ⟨b, (A.coord i).injective (smul_right_injective _ ne (by simpa only [e, mul_zsmul, map_zsmul] using congrArg (A.coord i) k))⟩

theorem limit_red (x : M.elements.E A) (ne : N ≠ 0) : (N • x).1 _ (A.red N) = 0 :=
  (x.2.1 (π := A.red N) (g := 0) ((A.red_eq_zero ne).mono fun _ h a => ((h _).2 ⟨a, rfl⟩).symm)).symm.trans (by simp)

theorem limit_divide {x : M.elements.E (int I)} (ne : N ≠ 0) (h : x ∈ Sub.box M 0 (t + N.size)) :
    ∃ y ∈ Sub.box M 0 t, ∃ z ∈ Sub.box M 0 N.size, x = N • y + z := by
  obtain ⟨_, ⟨y, a, rfl⟩, z, b, e⟩ := AddSubgroup.mem_sup.1 <|
    (Sub.mem_iff (((Sub.box M 0 t).map (N • .id (int I))).sup (.box M 0 N.size)) (x := x)).2 fun B π => by
      change _ ∈ M.finBox 0 t _ ⊔ M.finBox 0 N.size π
      rw [finBox_int, finBox_int, M.ray_congr (α' := fun i => N.out i • π i 1) t (.of_forall fun i => by exact map_zsmul (π i) (N.out i) 1)]
      exact M.ray_divide _ t ne _ (Sub.mem_β.1 h B π)
  exact ⟨y, a, z, b, e.symm⟩

variable (M) in
def free : Model I where
  toElements := M.elements
  Noise := M.Sub
  sup := Sub.sup
  map f Y := Y.map f
  pull f Y Z := (Y.exists_pull' f Z).choose
  iSup := Sub.iSup
  mem_sup := AddSubgroup.mem_sup
  mem_map := .rfl
  mem_pull := (Sub.exists_pull' ..).choose_spec _
  iSup_le h := by simp only [Sub.subset_iff, Sub.im_iSup_le h]; grind
  mem_pi := Sub.mem_pi
  internal_sup := Sub.internal_sup internal_id.fst internal_id.snd
  internal_map := Sub.internal_map internal_id.snd internal_id.fst
  internal_pull := .of_seq fun _ p => let ⟨_, h, e⟩ := Sub.exists_pull p.fst p.snd.fst p.snd.snd
    h.congr fun j => SetLike.ext fun x => (e j x).trans ((Sub.exists_pull' ..).choose_spec x).symm
  internal_iSup := Sub.internal_iSup
  β := Sub.box M 0
  box := Sub.box M
  mem_box := Sub.mem_box
  internal_box := Sub.internal_box
  le_box Y := Y.bound.imp fun t h _ m _ π => h π (Sub.ev_mem m π)
  β_zero {x : M.elements.E _} h := limit_eq_zero h ((int I).separates_red one_ne_zero (by simp))
    (one_smul I.Z x ▸ limit_red x one_ne_zero)
  hom_mem {N _ _ _} h le := Sub.mem_β.2 fun B π => ray_le (.of_forall fun i => map_zsmul (π i) (N.out i) 1) le
    (Sub.mem_β.1 h B fun i => (π i).comp ((N • Hom.id (int I)).out i))
  hom_divide := limit_divide
  hom_cancel {N w} (x : M.elements.E _) ne h := by
    obtain ⟨y, a, z, b, e⟩ := limit_divide (x := N • x) ne h
    obtain rfl : z = N • (x - y) := by rw [smul_sub, e, add_sub_cancel_left]
    rwa [sub_eq_zero.1 (limit_smul_eq_zero ne (limit_eq_zero b ((int I).separates_red ne le_rfl) (limit_red (x - y) ne)))]

end FiniteCoverTheory.DivisibilityMarkings.BoxModel
