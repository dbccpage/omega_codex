import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.CocycleValues.Level
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Exactness
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Global
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open Matrix Filter Topology NumberField
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Val
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} {y : n → k} {φ : (n → k) → ℂ} {Γ : Type} [CommGroup Γ]
local notation "𝐞" => Z.K.emb X.Φ
open CechFormalProperties

section
variable {J : Type} [Fintype J] [DecidableEq J] {o : Fin d ≃ J} {x : J → ℂ} {S : Set (ChartCandidate J)} {c : List (ChartCandidate J) → Fn J} {a : ℂ}

theorem pole_mul (h : Pole x o S c a) (b : ℂ) : Pole x o S (fun s => cst b * c s) (b * a) := by
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h
  refine ⟨t, fun s => cst b * e s, h1, fun s => mul_mem (cst_mem b) (h2 s), fun n => h3 (right_ne_zero_of_mul n), fun U h =>
    mem_of_eq (Ideal.mul_mem_left _ (cst b) (h4 U h)) ?_⟩
  rw [cob_mul, map_mul, mul_sub, mul_add, mul_assoc]

theorem pole_bd (h : CechLocalCohomology.Bd S (fun s => (mer s x).toAddSubgroup) d c) : Pole x o S c 0 := by
  obtain ⟨e, m, h⟩ := h
  refine ⟨0, e, fun _ _ => zero_mem _, m, by simp, fun U k => ?_⟩
  rw [map_zero, zero_mul, zero_add, h _ ⟨by simp, by simpa⟩, sub_self]; exact zero_mem _

def rep (ρ : Γ →* GL J ℂ) : Representation ℂ Γ (Fn J) where
  toFun g := ⟨pullHom (ρ g), fun c F => F.inductionOn fun _ => congrArg Germ.ofFun (funext fun _ => mul_left_comm _ c _)⟩
  map_one' := LinearMap.ext fun F => show Fn.pull (ρ 1) F = F by rw [map_one, pull_one]
  map_mul' g h := LinearMap.ext fun F => show Fn.pull (ρ (g * h)) F = _ by rw [mul_comm, map_mul, pull_mul]; rfl

theorem rat_map {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) {G : AddSubgroup A} {G' : AddSubgroup B}
    (h : G ≤ G'.comap f) : rat G ≤ (rat G').comap f := fun x ⟨m, a, b⟩ => ⟨m, a, by rw [← map_nsmul]; exact h b⟩
end

variable {s : List (ChartCandidate (n × X.Φ))} {F : Fn (n × X.Φ)}

theorem mem_rat (hs : ∀ U ∈ s, IsChart X N U) :
    F ∈ rat (sec X N y s) ↔ ∃ (c : ℂ) (m : ℕ) (θ : _), IsTheta X N y (m • (s.map Prod.fst).sum) θ ∧ 
      F = cst c * (↑(θ / den s ^ m) : Fn (n × X.Φ)) := by
  have e (m : ℕ) (F : Fn (n × X.Φ)) : m • F = cst m * F := by rw [map_natCast, nsmul_eq_mul]
  constructor
  · rintro ⟨a, a0, h⟩
    obtain ⟨m, θ, h, q⟩ := (mem_sec hs).1 h
    exact ⟨(a : ℂ)⁻¹, m, θ, h, by rw [← q, e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by simpa), map_one, one_mul]⟩
  · rintro ⟨c, m, θ, h, rfl⟩
    obtain ⟨a, l⟩ := pow_unbounded_of_one_lt ‖X.ι c‖ (Nat.one_lt_cast.2 hp.out.one_lt)
    refine ⟨p ^ a, pow_ne_zero _ hp.out.ne_zero, (mem_sec hs).2 ⟨m, _, theta_smul h (c := (p ^ a : ℕ) * c) ?_, ?_⟩⟩
    · simpa [CechFormalProperties.norm_p] using inv_mul_le_one_of_le₀ l.le (by positivity)
    · rw [e, ← mul_assoc, ← map_mul]; exact congrArg Germ.ofFun (funext fun _ => (mul_div_assoc _ _ _).symm)

theorem sec_nil (y1 : ¬ Dvd X N y) (h : F ∈ sec X N y []) : F = 0 := by
  have : (↑(fun s : List (ChartCandidate (n × X.Φ)) => if s.length = 0 then F else 0) : Cx X n N) = ↑fun _ : List (ChartCandidate (n × X.Φ)) => (0 : Fn (n × X.Φ)) :=
    (glob_zero y1).le (coe_mem _ (.of_forall fun s => by cases s <;> simp [h]))
  have := congrArg atNil this
  rwa [atNil_coe, atNil_coe] at this

theorem chr_nontrivial (y1 : ¬ Dvd X N y) : ∃ᶠ a in tower X n N, chr y a ≠ 1 := fun h => by
  have t := theta_one (X := X) (N := N) (n := n)
  have := sec_nil y1 (AddSubgroup.subset_closure ⟨0, 1, by
    rw [zero_smul]; exact ⟨t.1, (t.2.and h).mono fun a h => by rw [h.1, chr_zero, not_not.1 h.2], t.3⟩, rfl⟩)
  obtain ⟨z, h⟩ := (dense_of_mem_residual (Germ.coe_eq.1 this)).nonempty
  simp at h

variable (o : Fin d ≃ n × X.Φ) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) (hφ : φ ∈ ball X N y)

variable (N y) in
structure Coc (S : Set (ChartCandidate (n × X.Φ))) (c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ)) (ψ : (n → k) → ℂ) : Prop where
  mem : ∀ s, CechLocalCohomology.IsListOfLengthIn S d s → c s ∈ rat (sec X N y s)
  cyc : CechLocalCohomology.Cyc S d c
  pole : ∀ x, Pole (𝐞 x) o S c (ψ x)

variable {o} in
theorem Coc.sub {S c c' ψ ψ'} (h : Coc N y o S c ψ) (h' : Coc N y o S c' ψ') : Coc N y o S (c - c') (ψ - ψ') :=
  ⟨fun s m => sub_mem (h.1 s m) (h'.1 s m), fun s m => cob_sub.trans (by rw [h.2 s m, h'.2 s m, sub_self]), fun x => (h.3 x).sub (h'.3 x)⟩

include y0 y1 hφ

theorem exists_cocycle_with_poles : ∃ c, Coc N y o (off X N φ) c φ := by
  classical
  obtain ⟨a, ha, per⟩ := tower_basis.eventually_iff.1 (ball_per hφ)
  obtain ⟨s, ne, hs⟩ := ball_reps hφ (CechLocalCohomology.isLevel_lat (ne_of_norm ha))
  let q (x : n → k) := (CechLocalCohomology.lat X n a).mkQ (𝐞 x)
  have hq (l x) : (∀ i, IsIntegral ℤ ((l i - x i) / a)) ↔ q l = q x :=
    ((Submodule.Quotient.eq _).trans (by rw [← map_sub]; exact CechLocalCohomology.mem_lat)).symm
  suffices ∀ t ⊆ s.image q, ∃ c, Coc N y o (off X N φ) c fun l => if q l ∈ t then φ l else 0 by
    convert this _ le_rfl with _ l
    refine (ite_eq_left_iff.2 (not_imp_comm.1 fun h => ?_)).symm
    exact Finset.mem_image.2 ((hs l (Ne.symm h)).imp fun x h => ⟨h.1, ((hq l x).1 (CechLocalCohomology.mem_lat.1 h.2)).symm⟩)
  intro t le
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => zero_mem _, fun _ _ => cob_zero, fun _ => pole_bd .zero⟩
  | insert x t nm ih =>
    rw [Finset.insert_subset_iff, Finset.mem_image] at le
    obtain ⟨⟨x, hx, rfl⟩, le⟩ := le
    obtain ⟨c, hc⟩ := ih le
    have val (l) (h : q l = q x) : φ l = φ x / chr y x * chr y l := by
      rw [← add_sub_cancel x l, per (x := l - x) ((hq l x).2 h), chr_add]; field_simp [chr_ne]
    obtain ⟨c', m, z, pl⟩ := CechLocalCohomology.poles_rat o (S := off X N φ) y0 y1 ha x fun U h =>
      ⟨h.1, fun l hl => h.2 l (by simp [val l ((hq l x).1 hl), chr_ne, ne x hx])⟩
    have h : Coc N y o (off X N φ) (fun s => cst (-(φ x / chr y x)) * c' s) _ := ⟨fun s h => by
      have k := fun U m => (h.2 U m).1
      obtain ⟨b, e, θ, t, e⟩ := (mem_rat k).1 (m s h)
      exact (mem_rat k).2 ⟨_, _, θ, t, by rw [e, ← mul_assoc, ← map_mul]⟩, fun s h => by rw [cob_mul, z s h, mul_zero],
      fun l => pole_mul (pole_of (pl l) le_rfl) _⟩
    refine ⟨_, cast (congrArg _ (funext fun l => ?_)) (hc.sub h)⟩
    by_cases e : q l = q x <;> simp [hq, e, nm, val l]

theorem exists_inv (d0 : d ≠ 0) (γ : Γ →* GL n k) (hγ : ∀ g, γ g ∈ sym X N y φ) {I : Type} [MulAction Γ I]
    (free : ∀ (g : Γ) (i : I), g • i = i → g = 1) (e : I → ChartCandidate (n × X.Φ)) (π : ChartCandidate (n × X.Φ) → I) (he : ∀ i, e i ∈ off X N φ)
    (πe : ∀ i, π (e i) = i) (eπ : ∀ U ∈ off X N φ, e (π U) = U) (sm : ∀ g i, e (g • i) = ChartCandidate.pull (X.gl (γ g)) (e i)) :
    ∃ c : List I → Fn (n × X.Φ), Equivariant (rep (X.gl.comp γ)) c ∧ (∀ s, cob c s = 0) ∧ (∀ s, s.length ≠ d → c s = 0) ∧
      (∀ s, c s ∈ rat (sec X N y (s.map e))) ∧ ∀ x, Pole (𝐞 x) o (off X N φ) (fun s => c (s.map π)) (φ x) := by
  obtain ⟨c, hc⟩ := exists_cocycle_with_poles o y0 y1 hφ
  have ch (s : List I) : ∀ U ∈ s.map e, IsChart X N U := List.forall_mem_map.2 fun i _ => (he i).1
  have inn {s : List I} {r} (h : s.length = r) : CechLocalCohomology.IsListOfLengthIn (off X N φ) r (s.map e) := ⟨by simpa, List.forall_mem_map.2 fun i _ => he i⟩
  have back {s : List _} (h : ∀ U ∈ s, U ∈ off X N φ) : (s.map π).map e = s := by
    rw [List.map_map]; exact (List.map_congr_left fun U m => eπ U (h U m)).trans s.map_id
  have sm' (g) (s : List I) : (s.map (g • ·)).map e = (s.map e).map (ChartCandidate.pull (X.gl (γ g))) := by simp [sm]
  have pull (g s) := rat_map _ (sec_pull (hγ g).1 (hγ g).2.1 s)
  have P : IsPresheaf (rep (X.gl.comp γ)) fun s : List I => rat (sec X N y (s.map e)) := ⟨fun F h => by
    obtain ⟨b, m, θ, t, rfl⟩ := (mem_rat (ch [])).1 h
    exact mul_eq_zero_of_right _ (sec_nil y1 (AddSubgroup.subset_closure ⟨m, θ, t, rfl⟩)),
    fun s t l => rat_map (.id _) (sec_mono (ch t) (List.map_subset e l)), fun g s F h => by rw [sm']; exact pull g _ h⟩
  have bd {r c} := CechLocalCohomology.bd_rat o (r := r) (c := c) (off_far hφ) (fun _ h => h.1) y0 y1
  obtain ⟨c', eq, b, hb, q⟩ := exists_equivariant (N := ⊥) (c := fun s => c (s.map e)) free P
    ⟨fun _ h => h, fun _ _ _ => le_rfl, by simp⟩ (fun _ => bot_le) d0 (fun r l f m z => by
      obtain ⟨b, hb, q⟩ := bd (c := fun s => f (s.map π)) l.le (fun s h => by simpa only [back h.2, SetLike.mem_coe] using m (s.map π) (by simp [h.1]))
        (fun s h => (cob_map _ _ _).symm.trans (z _ (by simp [h.1]))) (by omega)
      exact ⟨fun s => b (s.map e), fun s _ => hb _, fun s h => sub_eq_zero.2 (by rw [← cob_map, ← q _ (inn h)]; simp [Function.comp_def, πe])⟩)
    fun g => by
      have st : ∀ U ∈ off X N φ, ChartCandidate.pull (X.gl (γ g))⁻¹ U ∈ off X N φ := fun U => map_inv X.gl (γ g) ▸ off_pull (inv_mem (hγ g))
      have st' {r s} (h : CechLocalCohomology.IsListOfLengthIn (off X N φ) r s) : CechLocalCohomology.IsListOfLengthIn (off X N φ) r (s.map (ChartCandidate.pull (X.gl (γ g))⁻¹)) :=
        ⟨by simp [h.1], List.forall_mem_map.2 fun U m => st U (h.2 U m)⟩
      have h : Coc N y o (off X N φ) (fun s => pullHom (X.gl (γ g)) (c (s.map (ChartCandidate.pull (X.gl (γ g))⁻¹)))) φ :=
        ⟨fun s h => by have := pull g _ (hc.1 _ (st' h)); rwa [index_pull_inv_pull] at this,
          fun s h => by rw [← map_cob, ← cob_map, hc.2 _ (st' h), map_zero],
          fun x => Pole.pull (by rw [gl_emb, ← (hγ g).2.2 x]; exact hc.3 _) st⟩
      have h := h.sub hc; rw [sub_self] at h
      obtain ⟨b, hb, q⟩ := bd le_rfl h.1 h.2 fun _ x => (h.3 x).poleAt fun U h => ok_of_isChart h.1
      refine ⟨fun s => b (s.map e), fun s _ => hb _, fun s h => sub_eq_zero.2 ?_⟩
      rw [← cob_map, ← q _ (inn h), cochainRep_apply]; simp only [sm', map_inv]; rfl
  have q (s) (h : s.length = d) : (if s.length = d then c' s else 0) = c (s.map e) - cob b s := by
    rw [if_pos h, ← sub_eq_zero.1 (q s h)]; exact (sub_sub_cancel _ _).symm
  refine ⟨fun s => if s.length = d then c' s else 0, fun g s => ?_, fun s => ?_, fun s h => if_neg h, fun s => ?_, fun x => ?_⟩ <;> beta_reduce
  · rw [List.length_map]; split_ifs; exacts [eq g s, (map_zero _).symm]
  · by_cases h : s.length = d + 1
    · rw [cob_congr fun t _ l => q t (by omega), cob_sub, ← cob_map, hc.2 _ (inn h), cob_cob, sub_self]
    · exact cob_mem (S := (⊥ : AddSubgroup (Fn _))) fun t _ l => if_neg (by omega)
  · by_cases h : s.length = d
    · rw [q s h]; exact sub_mem (hc.1 _ (inn h)) (cob_mem fun t l k => P.mono l (hb t (by omega)))
    · rw [if_neg h]; exact zero_mem _
  · have := (hc.3 x).sub (pole_bd (c := c - fun s => if (s.map π).length = d then c' (s.map π) else 0)
      (.of (b := fun s => b (s.map π)) (fun s l h => by
        obtain ⟨a, m, θ, t, k⟩ := (mem_rat (ch _)).1 (hb (s.map π) (by simpa))
        rw [k, back h]; exact (mer s _).mul_mem (cst_mem _) (mem_mer_of_isMeromorphicWithPolesAlong ⟨m, θ, t.1 _, rfl⟩))
        fun s h => by rw [Pi.sub_apply, q _ (by simp [h.1]), back h.2, sub_sub_cancel, cob_map]))
    rwa [sub_sub_cancel, sub_zero] at this

end ArtinSoluble.C.Zeta.EisensteinKronecker.Val
