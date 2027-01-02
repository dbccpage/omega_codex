-- breakcode.lua — shared with obstruction_preamble.tex (one place, all papers).
--
-- Problem: pandoc gives multi-column tables fixed p{} columns. A long inline-code
-- identifier (OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_obstruction)
-- or a slash-joined word list (candidate/evidence/verifier/terminalizer/authority)
-- is one unbreakable unit that overruns its narrow column -> "Overfull \hbox" and
-- text running off the page.
--
-- Fix (LaTeX target only): rewrite the parsed AST so inline code wraps at . / _ -
-- AND at camelCase boundaries, and visible text wraps at /, by inserting
-- \allowbreak at each opportunity. \allowbreak is a zero-cost break: TeX uses it
-- only when a line would otherwise overrun, so short code is untouched and nothing
-- looks different unless it would have run off the page.
--
-- Why this is safe where the LaTeX-level attempts were not:
--   * Operates on the AST, so multi-byte UTF-8 (e.g. the "..." ellipsis inside a
--     code span) stays whole -- we only ever cut around ASCII bytes < 0x80.
--   * Only touches visible Str/Code inlines; header identifiers, \label and
--     \hypertarget anchors come from the identifier attribute, never from Str, so
--     cross-references are unaffected.
--   * Math is a Math element, never Str/Code, so equations are untouched.

if FORMAT ~= 'latex' and FORMAT ~= 'beamer' then
  return {}
end

local function allowbreak()
  return pandoc.RawInline('latex', '\\allowbreak{}')
end

local function is_upper(c) return c:match('%u') ~= nil end
local function is_lower(c) return c:match('%l') ~= nil end

-- Split inline code: break AFTER . / _ - and BEFORE an uppercase that follows a
-- lowercase (camelCase). Bytes >= 0x80 never match %u/%l or the separators, so
-- multi-byte glyphs are preserved intact inside one piece.
local code_seps = { ['.'] = true, ['/'] = true, ['_'] = true, ['-'] = true }

local function split_code(text, attr)
  local out = pandoc.Inlines({})
  local buf = {}
  local cuts = 0
  local prev = ''
  local function flush()
    out:insert(pandoc.Code(table.concat(buf), attr))
    out:insert(allowbreak())
    buf = {}
    cuts = cuts + 1
  end
  for i = 1, #text do
    local ch = text:sub(i, i)
    if is_upper(ch) and is_lower(prev) and #buf > 0 then flush() end  -- camelCase
    buf[#buf + 1] = ch
    if code_seps[ch] then flush() end                                  -- separator
    prev = ch
  end
  if #buf > 0 then out:insert(pandoc.Code(table.concat(buf), attr)) end
  if cuts == 0 then return nil end
  return out
end

-- Split visible text after each '/'.
local function split_text(text)
  local out = pandoc.Inlines({})
  local buf = {}
  local cuts = 0
  for i = 1, #text do
    local ch = text:sub(i, i)
    buf[#buf + 1] = ch
    if ch == '/' then
      out:insert(pandoc.Str(table.concat(buf)))
      out:insert(allowbreak())
      buf = {}
      cuts = cuts + 1
    end
  end
  if #buf > 0 then out:insert(pandoc.Str(table.concat(buf))) end
  if cuts == 0 then return nil end
  return out
end

return {
  {
    Code = function(el) return split_code(el.text, el.attr) end,
    Str = function(el) return split_text(el.text) end,
  },
}
