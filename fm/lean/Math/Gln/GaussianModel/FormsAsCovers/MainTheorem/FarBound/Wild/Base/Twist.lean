import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BoxSpans

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {a η : F}

theorem isUnit_of_central (c : ∀ b, Commute a b) (ne : a ≠ 0) : IsUnit a := by
  obtain ⟨n, l⟩ := Archimedean.arch 1 (norm_pos_iff.2 ne)
  obtain ⟨x, y, e⟩ := exists_compression (x := a) (n := n) (by simpa using l)
  simp only [← (c _).eq, mul_assoc, ← Finset.mul_sum] at e
  exact ⟨⟨_, _, e, (c _).eq ▸ e⟩, rfl⟩

namespace Grid
variable (Γ : Grid K F) {t s t' s' : ℕ}

theorem of_le (m : a ∈ Γ.sec t s) (p : t ≤ t' := by omega) (q : s ≤ s' := by omega) : a ∈ Γ.sec t' s' := by simpa [p, q] using Γ.mul m (Γ.one (t' - t) (s' - s))

theorem pow_mem (m : a ∈ Γ.sec t s) (n : ℕ) : a ^ n ∈ Γ.sec (t * n) (s * n) := n.rec (pow_zero a ▸ Γ.one ..) fun n i => pow_succ a n ▸ Γ.mul i m

abbrev coordinateFibreBand (unit : IsUnit Γ.x) : Band K F where
  toGrid := Γ
  ring := { carrier := {a | ∃ n, a ∈ Γ.sec n n}
            one_mem' := ⟨0, Γ.one ..⟩
            zero_mem' := ⟨0, zero_mem _⟩
            neg_mem' := .imp fun _ => neg_mem
            mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, Γ.mul a b⟩
            add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, add_mem (Γ.of_le a) (Γ.of_le b)⟩ }
  sec_le {t s _} m := ⟨t + s, Γ.of_le m⟩
  y := Γ.x
  y_mem := ⟨1, Γ.of_le Γ.mem.1⟩
  y_central a := (Γ.central a).1
  y_unit := unit
  reach := 1

variable {Γ} (inv : η * (Γ.ξ - 1) = 1)
include inv

theorem central_inv (a) : Commute η a :=
  have c (a) : Commute (Γ.ξ - 1) a := (Γ.central a).2.sub_left (.one_left _)
  Commute.units_inv_left (u := ⟨_, η, (c η).trans inv, inv⟩) (c a)

def twist : Grid K F where
  sec t s := (Γ.sec t s).map (lmul K (η ^ s))
  one t s := ⟨_, Γ.of_le (Γ.pow_mem (sub_mem Γ.mem.2 (Γ.one ..)) s), ((central_inv inv _).mul_pow s).symm.trans (by rw [inv, one_pow])⟩
  mul := by
    rintro t s t' s' _ _ ⟨a, i, rfl⟩ ⟨b, j, rfl⟩
    exact ⟨_, Γ.mul i j, (congrArg (· * (a * b)) (pow_add η s s')).trans (((central_inv inv a).pow_left s').mul_mul_mul_comm (η ^ s) b)⟩
  x := Γ.x
  ξ := η
  central a := ⟨(Γ.central a).1, central_inv inv a⟩
  mem := ⟨⟨_, Γ.mem.1, (congrArg (· * _) (pow_zero η)).trans (one_mul _)⟩, 1, Γ.one .., (mul_one _).trans (pow_one η)⟩

end Grid

theorem Space.map_mul {𝔸 : Space F} (Z : 𝔸.Sub) (a b) : Z.map (𝔸.φ (a * b)) = (Z.map (𝔸.φ b)).map (𝔸.φ a) := by rw [_root_.map_mul]; exact map_comp ..

namespace Free
variable {Γ : Grid K F} (E : Free Γ) {t s t' s' : ℕ}

theorem row_mono (p : t ≤ t' := by omega) (q : s ≤ s' := by omega) : E.row t s ≤ E.row t' s' := fun _ m => by simpa [p, q] using E.keeps (Γ.one (t' - t) (s' - s)) m

def Divides : Prop := ∀ k t s, E.G (E.row (k + t) s) (E.row k s ⊔ (E.row t s).map (E.φ (Γ.x ^ k))) = 0

theorem hi_band_unit (unit) : hi (𝔹 := Γ.coordinateFibreBand unit) E = ⨆ t, ⨆ s, E.row t s := le_antisymm
  (iSup₂_le fun _ ⟨_, m⟩ => map_le_iff_le_comap.2 <| iSup₂_le fun _ _ _ i => le_iSup₂ (f := E.row) _ _ (E.keeps m i)) (iSup₂_le (row_le (𝔹 := Γ.coordinateFibreBand unit) E))

variable {E}

abbrev Divides.box (h : E.Divides) (unit) {γ m} (monic : E.Monic γ m) : Box (Γ.coordinateFibreBand unit) where
  toFree := E
  monic
  finite k := by
    nth_rw 1 [hi_band_unit]
    exact E.G.iSup_eq_zero.2 fun t => E.G.iSup_eq_zero.2 fun s => bot_unique <| (h k t s).le.trans' <|
      E.G.mono E.row_mono (sup_le_sup (le_iSup_of_le s (E.row_mono (one_mul k).ge)) (map_mono (row_le (𝔹 := Γ.coordinateFibreBand unit) E ..)))
  γ
  m

variable (inv : η * (Γ.ξ - 1) = 1)

variable (E) in
abbrev twist : Free (Γ.twist inv) :=
  have c := Γ.central_inv inv
  have inj (s : ℕ) : Function.Injective (E.φ (η ^ s)) := ((Module.End.isUnit_iff _).1 (((isUnit_iff_exists.2 ⟨_, inv, (c _).eq ▸ inv⟩).pow s).map E.φ)).1
  have comm (s : ℕ) (a v) : E.φ (η ^ s) (E.φ a v) = E.φ a (E.φ (η ^ s) v) := LinearMap.congr_fun (((c a).pow_left s).map E.φ) v
  { toSpace := E.toSpace
    row t s := (E.row t s).map (E.φ (η ^ s))
    u := E.u
    pos := E.pos
    keeps := by
      rintro t s t' s' _ _ ⟨a, i, rfl⟩ ⟨v, j, rfl⟩
      refine ⟨_, E.keeps i j, show _ = E.φ (η ^ s' * a) _ from ?_⟩
      simp only [add_comm s, pow_add, map_mul, Module.End.mul_apply, comm s a]
    vol t s := by rw [Gauge.map_left, comap_bot, LinearMap.ker_eq_bot.2 (inj s), E.vol]
    div t s := bot_unique <| (E.G.mono_left (by
      rintro _ ⟨⟨v, i, rfl⟩, w, j, e⟩
      exact ⟨v, ⟨i, show E.φ Γ.x v ∈ _ from inj s (e.trans (comm ..).symm) ▸ j⟩, rfl⟩)).trans ((E.G.map_le ..).trans (E.div t s).le)
    step t s := bot_unique <| le_trans (E.G.anti_right <| map_le_iff_le_comap.2 <| by
      have k v (m : v ∈ E.row t (s + 1)) : E.φ (η ^ (s + 2)) v ∈ ((E.row t (s + 1)).map (E.φ (η ^ (s + 1)))).map (E.φ η) := by
        rw [← Space.map_mul, ← pow_succ']; exact mem_map_of_mem m
      refine sup_le (map_le_iff_le_comap.2 fun v m => mem_sup.2 ⟨_, k v m, _, mem_map_of_mem m, ?_⟩) fun v m => mem_sup_left (k v m)
      rw [← LinearMap.add_apply, ← map_add, ← Module.End.mul_apply, ← map_mul, ← sub_eq_iff_eq_add'.1 (show η ^ (s + 2) * Γ.ξ - η ^ (s + 2) = η ^ (s + 1) by
        rw [← mul_sub_one, pow_succ, mul_assoc, inv, mul_one])]) ((E.G.map_le ..).trans (E.step t s).le) }

theorem Divides.twist (h : E.Divides) : (E.twist inv).Divides := fun k t s => bot_unique <| le_of_eq_of_le (congrArg _ (by
  simp only [Submodule.map_sup, ← Space.map_mul, ((Γ.central_inv inv _).pow_left s).eq]; rfl)) ((E.G.map_le (E.φ (η ^ s)) ..).trans (h k t s).le)

theorem HasModels.twist {𝓜} (h : E.HasModels 𝓜) (mem : ∀ {t s v}, v ∈ E.row t s → ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Γ.sec t s) : (E.twist inv).HasModels 𝓜 where
  add := h.add
  smul := h.smul
  mem := by
    rintro t s _ ⟨v, m, rfl⟩
    filter_upwards [mem m, h.smul (η ^ s) v] with σ i e
    exact (Γ.twist inv).of_le (t := t) (s := s) ⟨_, i, e.symm⟩
  null := by
    rintro t s _ a ⟨v, m, rfl⟩ z
    rw [← Module.End.mul_apply, ← map_mul]
    exact h.null m ((z.and (h.smul (η ^ s) v)).mono fun σ k => by rw [mul_assoc, ← k.2, k.1])

end Free
end FormsAsCovers.Summit.Far.Tiles
