import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredFactors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ChartMaps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.True

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Seeds
open Grand.Variety hiding Term
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Thick (flow)
open scoped Pointwise Grand.Volume

theorem deep_twist {ι R : Type} [Ring R] {E u w : ι → R} {Z : ι → Subring R} (unit : ∀ i, IsUnit (u i) ∧ ∃ z ∈ Z i, u i * z = 1) (e : ∀ i, E i ∈ Z i) (x : ∀ i, u i ∈ Z i)
    (y : ∀ i, w i ∈ Z i) : ∀ (l : List ι) (r : ℕ), ∀ a ∈ deep (fun i => u i * E i * w i) l r, l.Pairwise (fun i j => ∀ a ∈ Z i, ∀ b ∈ Z j, Commute a b) →
      ∃ b ∈ multiples ⊤ (deep E l r : Set R), a = (l.map u).prod * b := by
  have comm {z : R} {l : List ι} (h : ∀ j ∈ l, Commute z (u j)) := Commute.list_prod_right (l.map u) z (List.forall_mem_map.2 h)
  apply deep_induction
  · intro l _
    obtain ⟨z, e⟩ := (List.prod_isUnit (L := l.map u) (List.forall_mem_map.2 fun i _ => (unit i).1)).exists_right_inv
    exact ⟨1 * z, mul_mem_multiples (by simp [deep]) (Subring.mem_top z), by rw [one_mul, e]⟩
  · intro i l r a _ ih c
    rw [List.pairwise_cons] at c
    obtain ⟨b, mem, rfl⟩ := ih c.2
    refine ⟨E i * (w i * b), deep_step i (deep_comm (Subring.mem_top _) (fun j k => c.1 j k _ (y i) _ (e j)) mem), ?_⟩
    rw [List.map_cons, List.prod_cons, mul_assoc, mul_assoc, (comm fun j k => c.1 j k _ (y i) _ (x j)).left_comm, (comm fun j k => c.1 j k _ (e i) _ (x j)).left_comm, mul_assoc]
  intro i l r a ih c
  rw [List.pairwise_cons] at c
  obtain ⟨⟨b, mem, rfl⟩, -, z, o, eq⟩ := And.intro (ih c.2) (unit i)
  refine ⟨z * b, deep_cons (P := ⊤) (E := E) (l := l) i r (deep_comm (Subring.mem_top z) (fun j k => c.1 j k _ o _ (e j)) mem), ?_⟩
  rw [List.map_cons, List.prod_cons, mul_assoc, ← (comm fun j k => c.1 j k _ o _ (x j)).left_comm, ← mul_assoc, eq, one_mul]

section
variable {ι R R' : Type} [OpField R] [OpField R'] {E E' u v : ι → R} {l : List ι} {r s : ℕ} {δ ε : ℝ} {Z : ι → Subring R}

def Deep (E : ι → R) (l : List ι) (r : ℕ) (δ : ℝ) : Prop := ∃ w, ‖w‖ ≤ δ ∧ ∀ a ∈ deep E l r, w ∣ a

theorem dvd_multiples {A : Set R} {w b P} (h : ∀ a ∈ A, w ∣ a) (m : b ∈ multiples P A) : w ∣ b :=
  AddSubgroup.closure_induction (mul_subset_iff.2 fun a m _ _ => (h a m).mul_right _) (dvd_zero _) (fun _ _ _ _ => dvd_add) (fun _ _ => dvd_neg.2) m

namespace Deep

theorem mono (h : Deep E l r δ) (k : δ ≤ ε) : Deep E l r ε := h.imp fun _ => .imp_left k.trans'

theorem map (φ : R →+* R') : Deep E l r δ → Deep (φ <| E ·) l r δ
  | ⟨w, n, h⟩ => ⟨φ w, by simpa, by simpa [deep_map] using fun a m => map_dvd φ (h a m)⟩

variable (c : l.Pairwise fun i j => ∀ ⦃a⦄, a ∈ Z i → ∀ ⦃b⦄, b ∈ Z j → Commute a b) (e : ∀ i, E i ∈ Z i)
include c e

theorem add (e' : ∀ i, E' i ∈ Z i) : Deep E l r δ → Deep E' l s ε → Deep (E + E') l (r + s) (δ + ε) := fun ⟨a, m, h⟩ ⟨b, n, k⟩ => by
  obtain ⟨w, x, y, le⟩ := exists_gcd a b
  refine ⟨w, by linarith, fun _ i => ?_⟩
  obtain ⟨p, i, q, j, e⟩ := AddSubgroup.mem_sup.1 (deep_add (c.imp fun h => ⟨h (e _) (e' _), h (e' _) (e _)⟩) r s (mul_mem_multiples i (one_mem _)))
  exact (((Dvd.intro _ x).trans (dvd_multiples h i)).add ((Dvd.intro _ y).trans (dvd_multiples k j))).trans (by rw [e, mul_one])

theorem mul (unit : ∀ i, IsUnit (u i) ∧ ∃ z ∈ Z i, u i * z = 1) (x : ∀ i, u i ∈ Z i) (y : ∀ i, v i ∈ Z i) : Deep E l r δ → Deep (u * E * v) l r δ := fun ⟨w, n, h⟩ => by
  refine ⟨(l.map u).prod * w, (rank_mul_le_right _ w).trans n, fun a m => ?_⟩
  obtain ⟨b, k, eq⟩ := deep_twist unit e x y l r a m c
  rw [eq]; exact mul_dvd_mul_left _ (dvd_multiples h k)

end Deep

def word {M : Type} [Monoid M] (X Y : ι → M) (l : List ι) (v : List Bool) : M := (l.zipWith (fun i b => cond b (X i) (Y i)) v).prod

theorem exists_bits {M : Type} [Ring M] (X Y : ι → M) : ∀ l r, ∀ a ∈ ball X Y l r, ∃ v : List Bool, (v.length = l.length ∧ v.count true ≤ r) ∧ word X Y l v = a :=
  ball_induction (fun _ => ⟨[], by simp [word]⟩) (fun _ _ _ _ ⟨v, h, e⟩ => ⟨false :: v, by simpa, by simp [word, ← e]⟩) fun _ _ _ _ ⟨v, h, e⟩ => ⟨true :: v, by simpa, by simp [word, ← e]⟩

end

abbrev Zones (l : List (Site ↪ Site)) : Prop := l.Pairwise fun J J' : Site ↪ Site => Disjoint (range J) (range J')

theorem exists_zones : ∀ k, ∃ l, Zones l ∧ l.length = k
  | 0 => ⟨[], by simp⟩
  | k + 1 => let ⟨l, h, e⟩ := exists_zones k; ⟨TestsBoundedBy.even :: l.map (·.trans TestsBoundedBy.odd), List.Pairwise.cons
    (List.forall_mem_map.2 fun J _ => disjoint_halves.mono_right (range_comp_subset_range J TestsBoundedBy.odd))
    (h.map _ fun J J' d => by simpa [← range_comp] using! (disjoint_image_iff TestsBoundedBy.odd.injective).2 d), by simpa⟩

section
variable {L F : Type} [OpField L] [OpField F] [Consts L F] [Serves L F] (P : Rep L F) {l : List (Site ↪ Site)} {r s : ℕ} {δ ε : ℝ} {a b ρ : F}

theorem move_apart {J J' : Site ↪ Site} (d : Disjoint (range J) (range J')) (a b : F) : moveHom J a ⫫ moveHom J' b :=
  (lies_move J (Nominal.lies a)).apart (lies_move J' (Nominal.lies b)) (d.mono (image_subset_range ..) (image_subset_range ..))

abbrev mix (a b : F) := word (moveHom · a) (moveHom · b)

theorem apart_mix {z : F} : ∀ {l : List (Site ↪ Site)} (v), (∀ J ∈ l, ∀ c, z ⫫ moveHom J (A := F) c) → z ⫫ mix a b l v
  | [], _, _ | _ :: _, [], _ => by simpa [word] using (Apart.of_fixed (smul_one · : ∀ g : 𝔖, g • (1 : F) = 1)).symm
  | J :: l, t :: v, h => (Apart.mul (show z ⫫ cond t (moveHom J a) (moveHom J b) by cases t <;> exact h J (by simp) _).symm
    (apart_mix (l := l) v fun J m => h J (by simp [m])).symm).symm

theorem Congruent.thin {Q : Type} [OpField Q] [Consts F Q] {x : F →ₒ Q} {𝓩 : Set (Valued x)} {θ} (h : Congruent 𝓩 θ ε a) (z : Zones l) (p : 0 < θ) (e : 0 ≤ ε) (r : ℕ) {t}
    (m : t ∈ 𝓩) : Blur.Dense.Thin ((r - 2) * θ) (2 ^ l.length * (4 * ε) ^ r) (t.z '' deep (fun J => px x (moveHom J a) - py x (moveHom J a)) l (r + r)) := by
  have eq (J) : t.z (px x (moveHom J a) - py x (moveHom J a)) = moveHom J (t.z (px x a - py x a)) :=
    .trans (congrArg _ (Subtype.ext ((congrArg₂ _ (hom_move ..) (hom_move ..)).trans (map_sub (moveHom J) ..).symm))) (t.move J _)
  exact (thin_deep (f := fun J => moveHom J (t.z (px x a - py x a))) (z.imp (move_apart · _ _)) p e (fun J => eq J ▸ t.int _) (fun _ => (rks_smul ..).trans_le (h t m)) r).mono
    le_rfl le_rfl (by simp only [← eq]; rw [deep_map]; simp)

namespace Rep

def zone (J : Site ↪ Site) : Subring P.R := .closure (range (P.e <| moveHom J ·) ∪ range (P.c <| moveHom J ·))

theorem e_mem (a J) : P.e (moveHom J a) ∈ P.zone J := Subring.subset_closure (.inl ⟨a, rfl⟩)
theorem c_mem (a J) : P.c (moveHom J a) ∈ P.zone J := Subring.subset_closure (.inr ⟨a, rfl⟩)

def err (a : F) (J : Site ↪ Site) : P.R := P.e (moveHom J a) - P.c (moveHom J a)

theorem err_mem (a J) : P.err a J ∈ P.zone J := sub_mem (P.e_mem _ _) (P.c_mem _ _)

variable (z : Zones l)
include z

theorem zones : l.Pairwise fun i j => ∀ ⦃a⦄, a ∈ P.zone i → ∀ ⦃b⦄, b ∈ P.zone j → Commute a b := z.imp fun d a m b n => by
  refine (Subring.closure_le (t := .centralizer {a})).2 (fun b n _ (e : _ = a) => e ▸ ((Subring.closure_le (t := .centralizer {b})).2 ?_ m b rfl).symm) n a rfl
  rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ rfl <;> obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := n <;> have := move_apart d s t
  exacts [this.symm.commute.map P.e, P.commute this.symm, (P.commute this).symm, this.symm.commute.map P.c]

variable {P}

theorem deep_left {E} (m : ∀ J, E J ∈ P.zone J) (u : IsUnit a) (h : Deep E l r δ) : Deep (fun J => P.e (moveHom J a) * E J) l r δ := by
  simpa using! h.mul (v := 1) (P.zones z) m (fun J => ⟨(u.map _).map _, _, P.e_mem u.unit⁻¹.1 J, by simp only [← map_mul, u.mul_val_inv, map_one]⟩)
    (P.e_mem a) fun _ => one_mem _

theorem deep_right {E} (m : ∀ J, E J ∈ P.zone J) (a) (h : Deep E l r δ) : Deep (fun J => E J * P.c (moveHom J a)) l r δ := by
  simpa using! h.mul (u := 1) (P.zones z) m (fun _ => ⟨isUnit_one, 1, by simp⟩) (fun _ => one_mem _) (P.c_mem a)

theorem deep_mul (u : IsUnit a) (h : Deep (P.err a) l r δ) (k : Deep (P.err b) l s ε) : Deep (P.err (a * b)) l (r + s) (δ + ε) := by
  convert (deep_right z (P.err_mem a) b h).add (P.zones z) (fun _ => mul_mem (P.err_mem _ _) (P.c_mem _ _)) (fun _ => mul_mem (P.e_mem _ _) (P.err_mem _ _))
    (deep_left z (P.err_mem b) u k)
  ext; simp only [err, map_mul, Pi.add_apply]; noncomm_ring

theorem deep_swap (u : IsUnit ρ) (comm : Commute a ρ) (near : ‖b - ρ * a‖ ≤ ε) (h : Deep (P.err a) l r δ) (s) :
    Deep (fun J => P.e (moveHom J b) * P.c (moveHom J ρ) - P.e (moveHom J ρ) * P.c (moveHom J b)) l (r + s + s) (δ + 2 * (2 ^ l.length * ε ^ s)) := by
  have small {t : F} (n : ‖t‖ ≤ ε) : Deep (moveHom · t) l s (2 ^ l.length * ε ^ s) :=
    (exists_dvd_deep (z.imp (move_apart · t t)) ((norm_nonneg _).trans n) (fun J => (norm_hom (moveHom J) t).trans_le n) s).imp fun _ => .symm
  have m (J) := mul_mem (P.err_mem a J) (P.c_mem ρ J)
  have m' (J) := add_mem (m J) (P.c_mem (a * ρ - b) J)
  convert (deep_left z m' u ((deep_right z (P.err_mem a) ρ h).add (P.zones z) m (P.c_mem _) ((small (t := a * ρ - b) (by rwa [norm_sub_rev, comm.eq])).map P.c))).add (P.zones z)
    (fun J => mul_mem (P.e_mem _ _) (m' J)) (fun _ => mul_mem (P.e_mem _ _) (P.c_mem _ _)) (deep_right z (P.e_mem _) ρ ((small near).map P.e)) using 1
  · ext; simp only [err, map_mul, map_sub, Pi.add_apply]; noncomm_ring
  ring

theorem exists_slight (S : Amalgam L F) (h : Deep (fun J => P.e (moveHom J b) * P.c (moveHom J ρ) - P.e (moveHom J ρ) * P.c (moveHom J b)) l (r + 1) δ)
    {V : Finset (List Bool)} (all : ∀ v : List Bool, v.length = l.length ∧ v.count true ≤ r → v ∈ V) : ∃ c : List Bool → ℤ,
      letI f (v) := S.x (mix b ρ l v) * S.y (mix ρ b l v); S.Slight P δ {f (.replicate l.length true) - ∑ v ∈ V, c v • f v} := by
  let f (a b : F) := (S.x a * S.y b, P.e a * P.c b)
  let X (a b : F) (J) := f (moveHom J a) (moveHom J b)
  have mul {a b c d} (ap : b ⫫ c) : f a b * f c d = f (a * c) (b * d) := by
    simp [f, (P.commute ap).mul_mul_mul_comm, (S.y.apart (S.x.apart ap.symm).symm).commute.mul_mul_mul_comm]
  have comm {J J' : Site ↪ Site} (d : Disjoint (range J) (range J')) (a b c e) : Commute (X a b J) (X c e J') :=
    (mul (move_apart d ..)).trans (.trans (congrArg₂ f (move_apart d ..).commute (move_apart d ..).commute) (mul (move_apart d.symm ..)).symm)
  have eq (v) : word (X b ρ) (X ρ b) l v = f (mix b ρ l v) (mix ρ b l v) := by
    clear h all
    induction z generalizing v with
    | nil => simp [word, f]; rfl
    | cons d _ ih =>
    obtain _ | ⟨_ | _, v⟩ := v; · simp [word, f]; rfl
    all_goals exact (congrArg (_ * ·) (ih v)).trans (mul (apart_mix v fun J m => move_apart (d J m) _))
  obtain ⟨u, m, rest⟩ := prod_mem_ball (X := X b ρ) (Y := X ρ b) (P := ⊤) (by simp) (by simp) (z.imp fun d => (comm d ..).sub_right (comm d ..)) r
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ (v := word (X b ρ) (X ρ b) l) (s := V)).1 ((Submodule.span_int_eq_addSubgroupClosure _).ge
    (AddSubgroup.closure_mono (fun a m => (exists_bits _ _ l r a m).imp fun v => .imp_left (all v)) m))
  rw [show (l.map (X b ρ)).prod = word (X b ρ) (X ρ b) l (.replicate l.length true) by simp [word, ← List.map_const', List.zipWith_map_right]] at rest
  simp only [eq] at rest
  obtain ⟨w, n, h⟩ := h
  have val := sub_mem (S.mem_values (P := P) (mix b ρ l (.replicate l.length true)) (mix ρ b l (.replicate l.length true)))
    (sum_mem fun v (_ : v ∈ V) => zsmul_mem (S.mem_values (mix b ρ l v) (mix ρ b l v)) (c v))
  refine ⟨c, (Amalgam.slight_of w n (forall_eq.2 ⟨_, val, AddSubgroup.closure_induction (p := fun (a : S.G × P.R) _ => w ∣ a.2) ?_ (dvd_zero _)
    (fun _ _ _ _ => dvd_add) (fun _ _ => dvd_neg.2) rest⟩)).mono le_rfl (singleton_subset_singleton.2 (by simp [Prod.fst_sum]))⟩
  rintro _ ⟨a, m, t, -, rfl⟩
  exact (h a.2 ((deep_map (.snd ..) (X b ρ - X ρ b) l _).ge (by simpa using ⟨_, m⟩))).mul_right _

end Rep
end

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {ε η w : ℝ}

theorem exists_fraction {q : X.F} (h : X.IsSystem ε 0 {q}) (u : IsUnit q) (p : 0 < ε) :
    ∃ᶠ N in X.systems (ε • X.first), ∃ β ∈ N, ∃ ρ ∈ N, IsUnit β ∧ IsUnit ρ ∧ Commute q ρ ∧ ‖β - ρ * q‖ ≤ 8 * ε := (Model.hasBasis_systems _).frequently_iff.2 fun η z => by
  obtain ⟨g, e : ev q = _⟩ := exists_move_eq TestsBoundedBy.even q
  obtain ⟨-, σ, m, y, big, small, h⟩ := h
  obtain ⟨b, n, near⟩ := mem_sup_ideal.1 (h _ ⟨q, rfl, rfl⟩)
  obtain ⟨⟨σ, rfl⟩, b, rfl⟩ := And.intro (mk₂_surjective σ) (mk₂_surjective b)
  have z : 0 < η / 3 := by positivity
  have late {s : ℕ × ℕ → X.F} (m : mk₂ s ∈ X.self.secs (ε • X.first)) :=
    Model.tendsto_systems.1 ((mk_mem_secs_iff_tendsto (z := s) (X.isBig_first.smul p).1).1 (mem_secs_of_mem_self_secs (X.isBig_first.smul p).1 m)) _ z
  replace near := (norm_le_of_dvd near).trans small
  rw [show ev (X.self.embed q) = mk₂ fun _ => ev q from (hom_move ..).symm, show od (mk₂ σ) = mk₂ (od <| σ ·) from move_mk₂ .., ← map_mul, ← map_sub] at near
  obtain ⟨i, ⟨m, n⟩, big, near⟩ := (((late m).and (late (zero_add (ε • X.first) ▸ n))).and (((tendsto_mk₂ σ).eventually_const_le (u := 1 - 2 * ε) (by linarith)).and
    ((tendsto_mk₂ _).eventually_le_const (near.trans_lt (lt_two_mul_self p))))).exists
  obtain ⟨⟨c, l, v⟩, c', l', v'⟩ := And.intro (exists_isUnit_add (K := X.k) (σ i)) (exists_isUnit_add (K := X.k) (b i))
  have one : ‖ev q * od (σ i + emb _ _ c) - b i‖ ≤ 4 * ε := by
    grw [map_add, mul_add, add_sub_right_comm, norm_add_le, show ‖ev q * od (σ i) - b i‖ ≤ _ from near, rank_mul_le_right, norm_hom, OpHom.rank_map]; linarith
  have sys {s} (h : X.IsSystem (η / 3) (ε • X.first) {s}) (c) : X.IsSystem (η / 2) (ε • X.first) {s + emb X.k _ c} :=
    ((h.union ((Model.isSystem_one (half_pos z)).mono le_rfl (X.isBig_first.smul p).2)).of_span (finite_singleton _) (singleton_subset_iff.2 (add_mem
      (Submodule.subset_span (.inl rfl)) (one_mul (emb X.k X.F c) ▸ Submodule.smul_mem _ (MulOpposite.op c) (Submodule.subset_span (.inr rfl)))))).mono (by linarith)
  refine ⟨_, (((sys n c').union ((sys m c).move TestsBoundedBy.odd)).copy g⁻¹).mono (add_halves η).le, _, ⟨_, .inl rfl, rfl⟩, _, ⟨_, .inr ⟨_, rfl, rfl⟩, rfl⟩,
    v'.map (MulSemiringAction.toRingHom _ _ g⁻¹), (v.map od).map (MulSemiringAction.toRingHom _ _ g⁻¹),
    inv_smul_smul g q ▸ e ▸ (commute_evenEmbedding_oddEmbedding q _).map (MulSemiringAction.toRingHom _ _ g⁻¹), ?_⟩
  have := (norm_sub_norm_le ..).trans one
  rw [isUnit_iff_rank.1 ((u.map ev).mul (v.map od))] at this
  grw [← rank_smul g, smul_sub, smul_mul', smul_inv_smul, smul_inv_smul, ← e, ← show _ = move _ (σ i + _) * _ from (commute_evenEmbedding_oddEmbedding q _).eq, add_sub_right_comm, norm_add_le,
    norm_sub_rev, one, OpHom.rank_map]; linarith

theorem isSystem_mix {D N} {a b : X.F} (h : X.IsSystem ε D N) (p : 0 < ε) (x : a ∈ N) (y : b ∈ N) (u : IsUnit a ∧ IsUnit b) {l} (z : Zones l) :
    ∀ v : List Bool, v.length = l.length → IsUnit (mix a b l v) ∧ X.IsSystem ((l.length + 1) * ε) ((l.length : ℝ) • D) {mix a b l v} := by
  induction z with
  | nil => simpa [word] using! Model.isSystem_one p
  | @cons J _ d _ ih =>
  rintro (_ | ⟨t, v⟩) e; · simp at e
  obtain ⟨unit, ih⟩ := ih v (by simpa using e)
  rw [show mix a b _ _ = moveHom J (cond t a b) * mix a b _ v by cases t <;> rfl]
  refine ⟨.mul (.map _ (by cases t <;> simp [u])) unit, ?_⟩
  simpa using! (((h.subset (N' := {cond t a b}) (by cases t <;> simpa)).move J).mul ih (by simpa using! apart_mix v fun J m => move_apart (d J m) _)).mono
    (le_of_eq (by ring)) (le_of_eq (by module))

theorem mix_scalar {z a b : X.F} (fix : ∀ g : 𝔖, g • z = z) : ∀ (l) (v : List Bool), v.length = l.length →
    mix (z * a) b l v = z ^ v.count true * mix a b l v ∧ mix b (z * a) l v = z ^ v.count false * mix b a l v
  | [], [], _ => by simp [word]
  | J :: l, t :: v, e => by
    have ih := mix_scalar (a := a) (b := b) fix l v (by simpa using e)
    have c (k s t) : moveHom J s * (z ^ k * t) = z ^ k * (moveHom J s * t) := ((Apart.of_fixed fix).commute.pow_left k).symm.left_comm t
    simp only [word] at ih
    cases t <;> simp only [word, List.zipWith_cons_cons, List.prod_cons, ih] <;> simp [-moveHom_apply, show moveHom J z = z from fix _, pow_succ', mul_assoc, c]

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι]

namespace Fibred

variable (B : Fibred 𝓖 X ι)

def letters : Set X.F := {a ∈ range (emb B.L X.F) ∪ ⋃ i, range (B.T.f i) | IsUnit a}

structure Flows where
  hom : ℚ → X.F →ₒ X.F
  inv {t} : 0 < t → ∀ a, hom t⁻¹ (hom t a) = a
  const {t} : 0 < t → ∀ a, hom t (emb X.k _ a) ∈ range (emb X.k X.F)
  small {t} : 0 < t → ∀ a, hom t (emb B.Ω _ a) ∈ range (emb B.Ω X.F)
  base {t} : 0 < t → ∀ a, hom t (emb B.L _ a) ∈ range (emb B.L X.F)
  factor {t} : 0 < t → ∀ i s, hom t (B.T.f i s) = B.T.f i (flow t s)
  x {t} : 0 < t → ∀ m φ, hom t ((X.chart m).x φ) = (X.chart m).x (t • φ)
  maps {t} : 0 < t → ∀ k, ∃ m f, (X.chart k).Maps (X.chart m) (hom t) f ∧ ∀ p φ, X.val m p (f φ) = t * X.val k p φ
  quot (m φ) : ∃ j : ℕ, ∀ V ∈ X.systems 0, ∃ q, IsUnit q ∧ {q} ∈ V ∧ (X.chart m).x φ * q ∈ B.letters ^ j

namespace Flows

variable {B} (Φ : B.Flows) {a : X.F}

theorem systems {t : ℚ} (p : 0 < t) {D} (c : Limit.IsConvex D) : Tendsto (Φ.hom t '' ·) (X.systems D) (X.systems ((t : ℝ) • D)) :=
  Model.Scales.systems (π := id) ⟨mod_cast p, Φ.const p, ⟨1, by simp⟩, Φ.maps p⟩ c (Limit.Divisors.smul_mem (by positivity) c) fun _ => le_rfl

def Sinks (a : X.F) (c m : ℕ) : Prop := ∀ᶠ t : ℚ in atTop, ∀ᶠ β in (𝓝 1).smallSets, ∀ R, Within (B := B) R β → ∀ γ > 0, ∀ᶠ r : ℕ in atTop,
  ∀ θ > 0, t ≤ r * θ → ∀ l, Zones l → l.length = m * r → Deep (R.err (Φ.hom θ a)) l (c * r) γ

theorem sinks_base (e : ∀ θ > 0, Φ.hom θ a ∈ range (emb B.L X.F)) (c m) : Φ.Sinks a (c + 1) m := .of_forall fun _ => .of_forall fun _ R _ γ q =>
  (eventually_gt_atTop 0).mono fun r _ θ p _ l _ _ => let ⟨_, e⟩ := e θ p; ⟨0, by simp [q.le], fun b m => deep_induction (p := fun _ r b => 0 < r → 0 ∣ b) (by simp)
    (by simp [Rep.err, ← e, moveHom_apply, ← hom_move, R.same]) (fun _ _ _ _ => id) _ _ b m (by positivity)⟩

theorem sinks_letter (h : a ∈ B.letters) (m) : Φ.Sinks a 2 m := by
  obtain ⟨⟨a, rfl⟩ | ⟨_, ⟨i, rfl⟩, a, rfl⟩, -⟩ := h
  · exact Φ.sinks_base (fun _ p => Φ.base p a) 1 m
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt one_pos (2 ^ m * 4 : ℝ)
  obtain ⟨t, t0, con⟩ := ((eventually_gt_atTop 0).and (eventually_congruent a e)).exists
  refine ((tendsto_ratCast_atTop_iff.2 tendsto_id).eventually_ge_atTop (2 * t)).mono fun s big => ?_
  filter_upwards [con] with β con R within γ q
  obtain ⟨ψ, val, dom⟩ := within i
  obtain ⟨δ, q, dom⟩ := dom γ q
  filter_upwards [eventually_ge_atTop 4, (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small).eventually_le_const q] with r r4 few θ p k l z len
  obtain ⟨w, n, h⟩ := dom _ (Finset.finite_toSet _) fun x i => ((con θ (mod_cast p)).thin z (by positivity) e.le r i).mono
    (by rw [← mul_div_assoc, one_le_div (by positivity)]; dsimp only [id] at big; nlinarith [show (4 : ℝ) ≤ r ∧ (s : ℝ) ≤ r * θ ∧ (0 : ℝ) < θ from mod_cast ⟨r4, k, p⟩])
    (by rwa [len, pow_mul, ← mul_pow, ← mul_assoc]) le_rfl
  rw [show R.err _ = fun J => ψ (px _ (moveHom J (flow θ a)) - py _ (moveHom J (flow θ a))) from funext fun J => by
    rw [map_sub, (val _).1, (val _).2, Φ.factor p, moveHom_apply, hom_move (B.T.f i)]; rfl, two_mul]
  exact ⟨w, n, by classical rw [deep_map]; convert Finset.forall_mem_image.2 h⟩

theorem sinks (m) : ∀ j, ∀ a ∈ B.letters ^ j, Φ.Sinks a (2 * j + 1) m
  | 0, a, (e : a = 1) => Φ.sinks_base (fun _ _ => ⟨1, by simp [e]⟩) 0 m
  | j + 1, _, h => by
    obtain ⟨a, x, b, y, rfl⟩ := pow_succ' B.letters j ▸ h
    refine ((Φ.sinks_letter x m).and (sinks m j b y)).mono fun t h => (h.1.and h.2).mono fun β h R w γ q =>
      ((h.1 R w _ (half_pos q)).and (h.2 R w _ (half_pos q))).mono fun r h θ p k l z e => ?_
    convert Rep.deep_mul z (x.2.map _) (h.1 θ p k l z e) (h.2 θ p k l z e) using 1 <;> first | ring1 | simp

theorem trade (Φ : B.Flows) (m) (φ : X.E m) (p : 0 < w) : ∃ t₀ > (0 : ℚ), ∀ᶠ β in (𝓝 1).smallSets, ∀ R, Within (B := B) R β → ∀ t ≥ t₀, ∀ γ > 0,
    ∃ (κ : Type) (_ : Fintype κ) (s : κ → ℚ), (∀ l, 0 ≤ s l ∧ s l ≤ w * t) ∧ ∀ (S : Amalgam B.L X.F), ∀ η > 0,
      letI N := {a | IsUnit a ∧ X.IsSystem η ((w * t) • X.first) {a}}; letI z (s : ℚ) := (X.chart m).x (s • φ)
      ∃ (σ τ : N) (a b : κ → N) (c : κ → ℤ), S.Slight R γ {S.x (z t * σ) * S.y τ - ∑ l, c l • (S.x (z (s l) * a l) * S.y (z (t - s l) * b l))} := by
  obtain ⟨⟨j, quot⟩, u, ratio⟩ := And.intro (Φ.quot m φ) (exists_nat_one_div_lt p)
  obtain ⟨ε, e, small, thin⟩ := ((eventually_lt_nhds (show (0 : ℝ) < 1 / (2 ^ ((u + 1) * (2 * j + 3)) * 8) by positivity)).and (eventually_le_nhds p)).exists_gt
  rw [lt_div_iff₀' (by positivity)] at small
  obtain ⟨q, unit, sys, mem⟩ := quot _ (Model.eventually_isSystem _ e)
  obtain ⟨t₀, t0, h⟩ := ((eventually_gt_atTop 0).and (Φ.sinks ((u + 1) * (2 * j + 3)) j _ mem)).exists
  refine ⟨(u + 1) * (2 * j + 3) * t₀, by positivity, h.mono fun β h R within t big γ z => ?_⟩
  obtain ⟨r, h, r0, few⟩ := ((h R within _ (half_pos z)).and ((eventually_gt_atTop 0).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) small).eventually_le_const (div_pos z four_pos)))).exists
  obtain ⟨l, zones, len⟩ := exists_zones ((u + 1) * (2 * j + 3) * r)
  have l0 : 0 < l.length := by rw [len]; positivity
  obtain ⟨θ, θ0, rfl⟩ : ∃ θ > 0, t = l.length * θ := ⟨t / l.length, by grw [← big.le]; positivity, by field_simp⟩
  obtain ⟨V, all⟩ := ((List.finite_length_eq Bool l.length).inter_of_left {v | v.count true ≤ (2 * j + 3) * r - 1}).exists_finset
  refine ⟨V, inferInstance, fun v => v.1.count true * θ, fun v => ⟨by positivity, ?_⟩, fun S η o => ?_⟩
  · push_cast; grw [((all _).1 v.2).2.out.trans (Nat.sub_le ..), ← ratio, len]; exact le_of_eq (by push_cast; field_simp)
  have o : 0 < η / (l.length + 1) := by positivity
  obtain ⟨N, ⟨b, x, ρ, y, u₁, u₂, comm, near⟩, sys⟩ := ((exists_fraction sys unit e).and_eventually (Model.tendsto_systems.1 (Φ.systems θ0 (X.isBig_first.smul e).1) _ o)).exists
  have letter {a b} (x : a ∈ N) (y : b ∈ N) (u : IsUnit a) (u' : IsUnit b) (v k) :=
    (isSystem_mix sys o (mem_image_of_mem _ x) (mem_image_of_mem _ y) ⟨u.map _, u'.map _⟩ zones v k).imp_right fun h =>
      h.mono (δ := η) (D' := (w * (l.length * θ : ℚ)) • X.first) (le_of_eq (by field_simp)) (by
        rw [smul_smul, smul_smul, mul_comm w]; exact smul_le_smul_of_nonneg_right (by push_cast; gcongr) X.first_nonneg)
  replace h := (Rep.deep_swap (b := Φ.hom θ ((X.chart m).x φ * b)) (ε := 8 * ε) zones (u₂.map (Φ.hom θ))
    (((Apart.of_fixed ((X.chart m).smul_x · φ)).commute.mul_left comm).map (Φ.hom θ)) (by
    grw [← map_mul, ← map_sub, OpHom.rank_map, ← (Apart.of_fixed ((X.chart m).smul_x · φ)).commute.left_comm, ← mul_sub, rank_mul_le_right, near])
      (h θ θ0 (le_of_mul_le_mul_left (big.le.trans_eq (by rw [len]; push_cast; ring)) (by positivity)) l zones len) r).mono (ε := γ)
        (by rw [len, pow_mul _ _ r, ← mul_pow, ← mul_assoc _ 8]; linarith)
  rw [show (2 * j + 1) * r + r + r = (2 * j + 3) * r - 1 + 1 by rw [Nat.sub_add_cancel (Nat.mul_pos (by omega) r0)]; ring, map_mul, Φ.x θ0] at h
  obtain ⟨c, h⟩ := Rep.exists_slight zones S h (V := V) (all · |>.2)
  refine ⟨⟨_, letter x y u₁ u₂ _ (List.length_replicate (a := true))⟩, ⟨_, letter y x u₂ u₁ _ (List.length_replicate (a := true))⟩,
    fun v => ⟨_, letter x y u₁ u₂ _ ((all _).1 v.2).1⟩, fun v => ⟨_, letter y x u₂ u₁ _ ((all _).1 v.2).1⟩, (c ·), ?_⟩
  have eq := mix_scalar (a := Φ.hom θ b) (b := Φ.hom θ ρ) ((X.chart m).smul_x · (θ • φ)) l
  simp only [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at eq
  rw [← V.sum_coe_sort] at h
  refine h.mono le_rfl (singleton_subset_singleton.2 (congrArg₂ _ (by simp [eq, List.count_replicate]) (Finset.sum_congr rfl fun v _ => ?_)))
  have k := ((all _).1 v.2).1.out
  simp only [eq v k]; rw [← k, ← v.1.count_true_add_count_false, Nat.cast_add, add_mul, add_sub_cancel_left]

end Flows
end Fibred
end FormsAsCovers.Summit.Diagonal.True
