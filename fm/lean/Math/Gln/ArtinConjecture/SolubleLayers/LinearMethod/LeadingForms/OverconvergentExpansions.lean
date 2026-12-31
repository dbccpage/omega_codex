import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.OverconvergentSolutions
namespace ArtinSoluble.L.Lead
open Groups Lines Expansion
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T : Lev K} {𝒢 : Groups K} {B : Base p}
  [B.Over K.toSubgroup] {A R ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing R]
  [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} {θ : Sys 𝒢 B A} {x : 𝒢.𝔸 B A S →+* R}

theorem Sys.Thru.exists_over (t : θ.Thru x Q) (ov : ∀ U : Lev K, S.S ⊆ U.S → (θ.Θ U).IsOver) (h : (plus S Q).S ⊆ T.S) (o : T.S ⊆ θ.Ω) :
    ∃ c : Finset ι → 𝒢.𝔸 B A T, (∀ J, (c J).IsOver) ∧ θ.Θ T = form c (fun i => 𝒢.u B A T (Q i).τ - 1) (fun i => 1 - 𝒢.u B A T (Q i).φ) ∧
      ∀ J, x (𝒢.lower B A (le_plus.trans h) (c J)) = x (𝒢.eul B θ.H S (T.S \ (plus S Q).S)) * θ.lead x Q J := by
  have l := le_plus.trans h
  let P (s : 𝒢.𝔸 B A T) : Prop := ∃ c : Finset ι → 𝒢.𝔸 B A T, (∀ J, (c J).IsOver) ∧
    s * θ.Θ T = form c (fun i => 𝒢.u B A T (Q i).τ - 1) (fun i => 1 - 𝒢.u B A T (Q i).φ) ∧
      ∀ J, x (𝒢.lower B A l (c J)) = x (𝒢.lower B A l s * 𝒢.eul B θ.H S (T.S \ (plus S Q).S)) * θ.lead x Q J
  have zero : P 0 := ⟨0, fun _ => (Bdry.dagger _ _).zero_mem, by simp [form], by simp⟩
  have add (a b) : P a → P b → P (a + b) := fun ⟨c, o, e, v⟩ ⟨c', o', e', v'⟩ =>
    ⟨c + c', fun J => (o J).add (o' J), by simp [form, add_mul, Finset.sum_add_distrib, e, e'], by simp [v, v', add_mul]⟩
  have mul {a b} (ha : Bdry.IsOver a) : P b → P (a * b) := fun ⟨c, o, e, v⟩ =>
    ⟨_, fun J => ha.mul (o J), by rw [mul_assoc, e, mul_form], by simp [v, mul_assoc]⟩
  have free (U) (f : Free T U B) : P (𝒢.eul B θ.H T (U.S \ T.S)) := by
    have e := t.isLead U (h.trans f.le) (t.free f o)
    obtain ⟨m, hm⟩ : ∃ m : Finset ι → Iwasawa A (𝒢.G U), ∀ c,
        form c (fun i => 𝒢.u B A U (Q i).τ - 1) (fun i => 1 - 𝒢.u B A U (Q i).φ) = ∑ J, c J * algebraMap _ _ (m J) :=
      ⟨mono (fun i => .of A (𝒢.cls U (Q i).τ) - 1) fun i => 1 - .of A (𝒢.cls U (Q i).φ), by simp [form, mono, u]⟩
    obtain ⟨c, oc, eq⟩ := (ov U (l.trans f.le)).exists_sum m <| e.elim fun c k => by
      rw [k.1, hm]; exact sum_mem fun J _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨J, rfl⟩))
    rw [← hm] at eq
    have e' : Exp x Q (l.trans f.le) (θ.Θ U) fun J => x (𝒢.lower B A (l.trans f.le) (c J)) := ⟨c, eq, fun _ => rfl⟩
    have := form_injective fun a b => (t.exists_arc h f a b).elim fun _ hF => (hF.lead e'.hasExpansion).unique (hF.lead e.hasExpansion)
    refine ⟨fun J => 𝒢.lower B A f.le (c J), fun J => Edge.isOver_map _ _ (oc J), ?_, fun J => ?_⟩
    · rw [← (t.norm.mono l).lower_eq f.le (t.free f o), eq]; simp [map_form]
    · rw [lower_lower, lower_eul _ (ps _ _), ← eul_tower h f.le]; exact congrFun this J
  suffices P 1 by simpa only [P, map_one, one_mul] using this
  clear_value P
  let 𝔞 : Ideal (Iwasawa A (𝒢.G T)) :=
    { carrier := {a | P (algebraMap _ _ a)}
      zero_mem' := by simpa
      add_mem' a b := by simpa using add _ _ a b
      smul_mem' a _ b := by simpa using mul (Bdry.isOver_algebraMap a) b }
  obtain ⟨n, f, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔞)
  have top := (t.eul.mono l).eq_top subset_rfl (.id (𝒢.𝔸 B A T)) (𝔞.map (algebraMap _ _)) fun U f => by
    have := free U f
    rw [Groups.eul, ι_apply] at this ⊢; exact Ideal.mem_map_of_mem _ this
  obtain ⟨y, hy, one⟩ := Bdry.IsOver.exists_sum (x := (1 : 𝒢.𝔸 B A T)) (Bdry.dagger _ _).one_mem f (by rw [Ideal.span, e, top]; trivial)
  exact one ▸ Finset.sum_induction _ P add zero fun i _ => mul (hy i) (e.le (Submodule.subset_span ⟨i, rfl⟩))

end ArtinSoluble.L.Lead
